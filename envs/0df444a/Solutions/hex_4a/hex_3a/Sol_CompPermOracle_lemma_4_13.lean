-- Prove2me | solution 1 for CompPermOracle.lemma_4_13
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T10:29:36.160549+00:00
-- url     : https://prove2.me/submissions/7bd2d069-2733-4de6-8c4b-3dcf7fda699c

import Mathlib
import Definitions.hex_91.hex_e1.Def_CompPermOracle_opTensor
import Definitions.hex_da.hex_fa.Def_CompPermOracle_PartialPerm
import Definitions.hex_40.hex_32.Def_CompPermOracle_swapOp
import Definitions.hex_79.hex_42.Def_CompPermOracle_cpO
import Definitions.hex_0d.hex_ed.Def_CompPermOracle_Levels
import Definitions.hex_3e.hex_5f.Def_CompPermOracle_incidence

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open CompPermOracle

namespace L413

open CompPermOracle

lemma sum_apply' {X ι : Type*} (s : Finset ι) (f : ι → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

lemma ket_apply {X : Type*} [DecidableEq X] (x y : X) :
    (ket x : Hil X) y = if y = x then 1 else 0 := by
  simp [ket, EuclideanSpace.single, PiLp.single_apply]

lemma inner_ket_left {X : Type*} [Fintype X] [DecidableEq X] (x : X) (w : Hil X) :
    inner ℂ (ket x) w = w x := by
  simp [ket, EuclideanSpace.inner_single_left]

lemma ketBra_apply {X Y : Type*} [Fintype X] [Fintype Y] (u : Hil Y) (v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  simp [ketBra]

lemma eq_sum_ket {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ a, v a • ket a := by
  ext x
  rw [sum_apply']
  simp [ket_apply]

variable {N : ℕ}

lemma addPair_apply_self (f : PartialPerm N) (x y : Fin N) (hx : f x = none)
    (hy : f.symm y = none) : addPair f x y x = some y := by
  simp [addPair, hx, hy]

lemma addPair_apply_ne (f : PartialPerm N) (x y : Fin N) (hx : f x = none)
    (hy : f.symm y = none) (u : Fin N) (hu : u ≠ x) : addPair f x y u = f u := by
  simp [addPair, hx, hy, hu]

lemma size_addPair (f : PartialPerm N) (x y : Fin N) (hx : f x = none)
    (hy : f.symm y = none) : size (addPair f x y) = size f + 1 := by
  unfold size
  have hset : (Finset.univ.filter fun u => ¬ NotInDom (addPair f x y) u) =
      insert x (Finset.univ.filter fun u => ¬ NotInDom f u) := by
    ext u
    rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    unfold NotInDom
    by_cases hu : u = x
    · subst hu; simp [addPair_apply_self f u y hx hy]
    · rw [addPair_apply_ne f x y hx hy u hu]; simp [hu]
  rw [hset, Finset.card_insert_of_notMem]
  intro hmem
  rw [Finset.mem_filter] at hmem
  exact hmem.2 hx

/-- The unnormalised completion sum `∑_{φ ∈ T_f} |φ⟩`. -/
noncomputable def Ssum (f : PartialPerm N) : Hil (Equiv.Perm (Fin N)) :=
  ∑ φ ∈ Finset.univ.filter (fun φ : Equiv.Perm (Fin N) => ∀ x y, f x = some y → φ x = y), ket φ

lemma completion_eq (f : PartialPerm N) :
    completion f = ((Real.sqrt ((N - size f).factorial : ℝ))⁻¹ : ℂ) • Ssum f := rfl

lemma assertP_ket (x y : Fin N) (ψ : Equiv.Perm (Fin N)) :
    assertP x y (ket ψ) = if ψ x = y then ket ψ else 0 := by
  rw [assertP, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

lemma assertP_Ssum (x y : Fin N) (f : PartialPerm N) :
    assertP x y (Ssum f) = ∑ φ ∈ (Finset.univ.filter
      (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v)).filter (fun φ => φ x = y),
        ket φ := by
  rw [Ssum, map_sum]
  simp only [assertP_ket]
  rw [← Finset.sum_filter]

noncomputable def spanP (P : PartialPerm N → Prop) : Submodule ℂ (Hil (PartialPerm N)) :=
  Submodule.span ℂ {v | ∃ f, P f ∧ v = ket f}

lemma support_zero (P : PartialPerm N → Prop) (a : Hil (PartialPerm N)) (ha : a ∈ spanP P)
    (g : PartialPerm N) (hg : ¬ P g) : a g = 0 := by
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    rw [ket_apply, if_neg]
    rintro rfl
    exact hg hf
  | zero => simp
  | add u w _ _ hu hw => simp [hu, hw]
  | smul c u _ hu => simp [hu]

lemma compressU_apply (x : Fin N) (a : Hil (PartialPerm N)) :
    compressU x a = a - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (ket h - plusState x h) a • (ket h - plusState x h) := by
  rw [compressU, ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply]

lemma compressU_adjoint (x : Fin N) :
    ContinuousLinearMap.adjoint (compressU x) = compressU x := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro a b
  rw [compressU_apply, compressU_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro h _
  rw [inner_smul_left, inner_smul_right, inner_conj_symm]
  ring

lemma size_symm_le (f : PartialPerm N) : size f.symm ≤ size f := by
  unfold size
  apply Finset.card_le_card_of_injOn (fun v => (f.symm v).getD v)
  · intro v hv
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv ⊢
    unfold NotInDom at hv ⊢
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hv
    simp only [hu, Option.getD_some]
    rw [(f.eq_some_iff).mp hu]
    simp
  · intro v hv v' hv' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hv hv'
    unfold NotInDom at hv hv'
    obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hv
    obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.mp hv'
    simp only [hu, hu', Option.getD_some] at he
    subst he
    have h1 := (f.eq_some_iff).mp hu
    have h2 := (f.eq_some_iff).mp hu'
    rw [h1] at h2
    exact Option.some.inj h2

lemma size_symm (f : PartialPerm N) : size f.symm = size f :=
  le_antisymm (size_symm_le f) (by simpa using size_symm_le f.symm)


/-! ### Completion sums -/

/-- The completion set `T_f`. -/
abbrev Tset (f : PartialPerm N) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun φ : Equiv.Perm (Fin N) => ∀ u v, f u = some v → φ u = v)

lemma Tfilter_addPair (f : PartialPerm N) (x y : Fin N) (hx : f x = none) (hy : f.symm y = none) :
    (Tset f).filter (fun φ => φ x = y) = Tset (addPair f x y) := by
  ext φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hφ, hxy⟩ u v huv
    by_cases hu : u = x
    · subst hu
      rw [addPair_apply_self f u y hx hy] at huv
      rw [hxy]; exact Option.some.inj huv
    · rw [addPair_apply_ne f x y hx hy u hu] at huv
      exact hφ u v huv
  · intro hφ
    refine ⟨fun u v huv => ?_, hφ x y (addPair_apply_self f x y hx hy)⟩
    by_cases hu : u = x
    · subst hu; rw [hx] at huv; exact absurd huv (by simp)
    · exact hφ u v (by rw [addPair_apply_ne f x y hx hy u hu]; exact huv)

lemma Tfilter_self (f : PartialPerm N) (x y : Fin N) (h : f x = some y) :
    (Tset f).filter (fun φ => φ x = y) = Tset f := by
  apply Finset.filter_true_of_mem
  intro φ hφ
  exact (Finset.mem_filter.mp hφ).2 x y h

lemma Tfilter_empty (f : PartialPerm N) (x y : Fin N) (h1 : f x ≠ some y)
    (h2 : ¬ (f x = none ∧ f.symm y = none)) :
    (Tset f).filter (fun φ => φ x = y) = ∅ := by
  apply Finset.filter_false_of_mem
  intro φ hφ hxy
  have hφ' := (Finset.mem_filter.mp hφ).2
  rcases hfx : f x with _ | y'
  · have hy : f.symm y ≠ none := fun h => h2 ⟨hfx, h⟩
    obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp hy
    have hfx' : f x' = some y := (f.eq_some_iff).mp hx'
    have := hφ' x' y hfx'
    have hxx : x' = x := φ.injective (this.trans hxy.symm)
    rw [hxx, hfx] at hfx'
    exact absurd hfx' (by simp)
  · have := hφ' x y' hfx
    apply h1
    rw [hfx, ← this, hxy]

lemma card_freeIm (h : PartialPerm N) : (freeIm h).card = N - size h := by
  have e1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := fun y => NotInIm h y)
  rw [Finset.card_univ, Fintype.card_fin] at e1
  have e2 : (Finset.univ.filter fun y => ¬ NotInIm h y).card = size h := by
    rw [← size_symm h]
    rfl
  unfold freeIm
  omega

lemma size_lt_of_notInDom (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) : size h < N := by
  unfold size
  calc (Finset.univ.filter fun u => ¬ NotInDom h u).card
      < (Finset.univ : Finset (Fin N)).card := by
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := hsub (Finset.mem_univ x)
        exact (Finset.mem_filter.mp this).2 hx
    _ = N := by simp

lemma image_mem_freeIm (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) (φ : Equiv.Perm (Fin N))
    (hφ : φ ∈ Tset h) : φ x ∈ freeIm h := by
  rw [freeIm, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  show h.symm (φ x) = none
  by_contra hne
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hne
  have hhu : h u = some (φ x) := (h.eq_some_iff).mp hu
  have := (Finset.mem_filter.mp hφ).2 u (φ x) hhu
  have hux : u = x := φ.injective this
  rw [hux] at hhu
  unfold NotInDom at hx
  rw [hx] at hhu
  exact absurd hhu (by simp)

lemma Ssum_partition (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) :
    Ssum h = ∑ b ∈ freeIm h, Ssum (addPair h x b) := by
  unfold Ssum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Equiv.Perm (Fin N) => φ x)
    (t := freeIm h) (fun φ hφ => image_mem_freeIm h x hx φ hφ)]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : h.symm b = none := (Finset.mem_filter.mp hb).2
  rw [Tfilter_addPair h x b hx hb']

lemma completion_partition (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) :
    ∑ b ∈ freeIm h, completion (addPair h x b) =
      ((Real.sqrt ((freeIm h).card : ℝ) : ℝ) : ℂ) • completion h := by
  have hs := size_lt_of_notInDom h x hx
  have hsz : ∀ b ∈ freeIm h, size (addPair h x b) = size h + 1 := fun b hb =>
    size_addPair h x b hx (Finset.mem_filter.mp hb).2
  have e1 : ∑ b ∈ freeIm h, completion (addPair h x b) =
      ((Real.sqrt ((N - (size h + 1)).factorial : ℝ))⁻¹ : ℂ) • Ssum h := by
    rw [Ssum_partition h x hx, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro b hb
    rw [completion_eq, hsz b hb]
  rw [e1, completion_eq, smul_smul, card_freeIm]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k, N - size h = k + 1 := ⟨N - size h - 1, by omega⟩
  have hk' : N - (size h + 1) = k := by omega
  rw [hk, hk', Nat.factorial_succ]
  push_cast
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.sqrt_mul h2.le]
  have h3 : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  have h4 : Real.sqrt ((k.factorial : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  push_cast
  have h3' : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
  have h4' : ((Real.sqrt ((k.factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h4
  field_simp

/-! ### Full synthesis -/

/-- Full synthesis `|f⟩ ↦ |T_f⟩` on all levels. -/
noncomputable def Esyn : Hil (PartialPerm N) →L[ℂ] Hil (Equiv.Perm (Fin N)) :=
  ∑ f, ketBra (completion f) (ket f)

lemma Esyn_apply (w : Hil (PartialPerm N)) : Esyn w = ∑ f, w f • completion f := by
  rw [Esyn, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left]

lemma Esyn_ket (g : PartialPerm N) : Esyn (ket g) = completion g := by
  rw [Esyn_apply]
  simp only [ket_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

lemma card_freeIm_pos (h : PartialPerm N) (x : Fin N) (hx : NotInDom h x) :
    (0 : ℝ) < (freeIm h).card := by
  rw [card_freeIm]
  have := size_lt_of_notInDom h x hx
  exact_mod_cast (by omega : 0 < N - size h)

lemma Esyn_plus (x : Fin N) (h : PartialPerm N) (hx : NotInDom h x) :
    Esyn (ket h - plusState x h) = 0 := by
  rw [map_sub, Esyn_ket, plusState, map_smul, map_sum]
  simp only [Esyn_ket]
  rw [completion_partition h x hx, smul_smul]
  have h' : ((Real.sqrt ((freeIm h).card : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (card_freeIm_pos h x hx)).ne'
  have : ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * ((Real.sqrt ((freeIm h).card : ℝ) : ℝ) : ℂ) = 1 :=
    inv_mul_cancel₀ h'
  rw [this, one_smul, sub_self]

lemma Esyn_compress (x : Fin N) (w : Hil (PartialPerm N)) : Esyn (compressU x w) = Esyn w := by
  rw [compressU_apply, map_sub, map_sum]
  simp only [map_smul]
  rw [Finset.sum_eq_zero, sub_zero]
  intro h hh
  rw [Esyn_plus x h (Finset.mem_filter.mp hh).2, smul_zero]

/-! ### The assertion operators on completions and kets -/

lemma assertP_completion (x y : Fin N) (f : PartialPerm N) :
    assertP x y (completion f) =
      (if f x = some y then completion f else 0) +
      (if f x = none ∧ f.symm y = none then
        ((Real.sqrt ((freeIm f).card : ℝ) : ℂ))⁻¹ • completion (addPair f x y) else 0) := by
  by_cases h1 : f x = some y
  · have h2 : ¬ (f x = none ∧ f.symm y = none) := fun h => by rw [h.1] at h1; simp at h1
    rw [if_pos h1, if_neg h2, add_zero, completion_eq, map_smul, assertP_Ssum, Tfilter_self f x y h1]
    rfl
  · rw [if_neg h1, zero_add]
    by_cases h2 : f x = none ∧ f.symm y = none
    · rw [if_pos h2, completion_eq, map_smul, assertP_Ssum, Tfilter_addPair f x y h2.1 h2.2,
        completion_eq, smul_smul]
      congr 1
      rw [size_addPair f x y h2.1 h2.2, card_freeIm]
      have hs := size_lt_of_notInDom f x h2.1
      obtain ⟨k, hk⟩ : ∃ k, N - size f = k + 1 := ⟨N - size f - 1, by omega⟩
      have hk' : N - (size f + 1) = k := by omega
      rw [hk, hk', Nat.factorial_succ]
      push_cast
      have h1' : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
      have h2' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.sqrt_mul h2'.le]
      have h3 : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr h2').ne'
      have h4 : ((Real.sqrt ((k.factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr h1').ne'
      push_cast
      field_simp
    · rw [if_neg h2, completion_eq, map_smul, assertP_Ssum, Tfilter_empty f x y h1 h2,
        Finset.sum_empty, smul_zero]

lemma assertL_ket (x y : Fin N) (g : PartialPerm N) :
    assertL x y (ket g) = if g x = some y then ket g else 0 := by
  rw [assertL, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  simp [Finset.sum_ite_eq', Finset.mem_filter]

lemma Esyn_assertL (x y : Fin N) (w : Hil (PartialPerm N)) :
    Esyn (assertL x y w) = ∑ f, if f x = some y then w f • completion f else 0 := by
  rw [assertL, ContinuousLinearMap.sum_apply, map_sum]
  simp only [ketBra_apply, inner_ket_left, map_smul, Esyn_ket]
  rw [Finset.sum_filter]

lemma Esyn_assertL_v (x y : Fin N) (h : PartialPerm N) (hx : NotInDom h x) :
    Esyn (assertL x y (ket h - plusState x h)) =
      -(if h.symm y = none then
        ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ • completion (addPair h x y) else 0) := by
  have hx' : h x = none := hx
  rw [map_sub, assertL_ket, if_neg (by rw [hx']; simp), plusState, map_smul, map_sum]
  have e : ∀ b ∈ freeIm h, assertL x y (ket (addPair h x b)) =
      if b = y then ket (addPair h x b) else 0 := by
    intro b hb
    rw [assertL_ket, addPair_apply_self h x b hx' (Finset.mem_filter.mp hb).2]
    simp
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  by_cases hy : h.symm y = none
  · have hy' : y ∈ freeIm h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
    rw [if_pos hy', if_pos hy, zero_sub, map_neg, map_smul, Esyn_ket]
  · have hy' : y ∉ freeIm h := fun hm => hy (Finset.mem_filter.mp hm).2
    rw [if_neg hy', if_neg hy]
    simp

lemma inner_v (x : Fin N) (h : PartialPerm N) (w : Hil (PartialPerm N)) :
    inner ℂ (ket h - plusState x h) w =
      w h - ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * ∑ b ∈ freeIm h, w (addPair h x b) := by
  rw [inner_sub_left, inner_ket_left, plusState, inner_smul_left, sum_inner]
  simp only [inner_ket_left]
  congr 2
  rw [map_inv₀, Complex.conj_ofReal]

/-! ### The frame range `K_r` -/

lemma Kr_apply (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ∃ ψ, ∀ g, a g = inner ℂ (Gam N r (ket g)) ψ := by
  obtain ⟨ψ, rfl⟩ := ha
  refine ⟨ψ, fun g => ?_⟩
  rw [← inner_ket_left, ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right]

lemma synth_ket (r : ℕ) (g : PartialPerm N) :
    synth N r (ket g) = if size g = r then completion g else 0 := by
  rw [synth, ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp [levelSet]

lemma Kr_support (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) (g : PartialPerm N)
    (hg : size g ≠ r) : a g = 0 := by
  obtain ⟨ψ, hψ⟩ := Kr_apply r a ha
  rw [hψ, Gam, ContinuousLinearMap.comp_apply, synth_ket, if_neg hg, map_zero, inner_zero_left]

lemma ProjLevel_completion (s : ℕ) (h : PartialPerm N) (hs : size h = s) :
    ProjLevel N (s + 1) (completion h) = 0 := by
  rw [ProjLevel, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  have hu2 : u ∈ (Hle N s)ᗮ := (Submodule.mem_inf.mp hu).2
  have hc : completion h ∈ Hle N s := Submodule.subset_span ⟨h, hs.le, rfl⟩
  exact Submodule.inner_left_of_mem_orthogonal hc hu2

lemma Kr_zero_sum (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) (x : Fin N)
    (h : PartialPerm N) (hx : NotInDom h x) : ∑ b ∈ freeIm h, a (addPair h x b) = 0 := by
  obtain ⟨ψ, hψ⟩ := Kr_apply r a ha
  simp only [hψ]
  rw [← sum_inner, ← map_sum]
  have hsz : ∀ b ∈ freeIm h, size (addPair h x b) = size h + 1 := fun b hb =>
    size_addPair h x b hx (Finset.mem_filter.mp hb).2
  by_cases hr : size h + 1 = r
  · subst hr
    rw [Gam, ContinuousLinearMap.comp_apply, map_sum]
    have e : ∑ b ∈ freeIm h, synth N (size h + 1) (ket (addPair h x b)) =
        ∑ b ∈ freeIm h, completion (addPair h x b) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [synth_ket, if_pos (hsz b hb)]
    rw [e, completion_partition h x hx, map_smul, ProjLevel_completion (size h) h rfl, smul_zero,
      inner_zero_left]
  · rw [map_sum, Finset.sum_eq_zero, inner_zero_left]
    intro b hb
    rw [Gam, ContinuousLinearMap.comp_apply, synth_ket, if_neg (by rw [hsz b hb]; exact hr),
      map_zero]

lemma assertP_inner (x y : Fin N) (v w : Hil (Equiv.Perm (Fin N))) :
    inner ℂ (assertP x y v) w = inner ℂ v (assertP x y w) := by
  rw [assertP, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro φ _
  rw [ketBra_apply, ketBra_apply, inner_smul_left, inner_smul_right, inner_ket_left, inner_ket_left,
    ← inner_conj_symm v (ket φ), inner_ket_left]
  ring

/-! ### Orthogonal decomposition -/

lemma Hle_mono {r s : ℕ} (h : r ≤ s) : Hle N r ≤ Hle N s := by
  apply Submodule.span_mono
  rintro v ⟨f, hf, rfl⟩
  exact ⟨f, hf.trans h, rfl⟩

/-! ### Coefficients of the compression -/

lemma compress_coeff (x : Fin N) (w : Hil (PartialPerm N)) (g : PartialPerm N) :
    compressU x w g = w g - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (ket h - plusState x h) w * (ket h - plusState x h) g := by
  rw [compressU_apply, PiLp.sub_apply, sum_apply']
  simp only [PiLp.smul_apply, smul_eq_mul]

lemma v_coeff (x : Fin N) (h g : PartialPerm N) :
    (ket h - plusState x h) g = (if g = h then 1 else 0) -
      ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ *
        ∑ b ∈ freeIm h, (if g = addPair h x b then 1 else 0) := by
  rw [PiLp.sub_apply, ket_apply, plusState, PiLp.smul_apply, sum_apply', smul_eq_mul]
  simp only [ket_apply]

lemma assertL_coeff (x y : Fin N) (w : Hil (PartialPerm N)) (f : PartialPerm N) :
    assertL x y w f = if f x = some y then w f else 0 := by
  rw [assertL, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_filter]

/-- `C_x a` agrees with `a` off the compression vectors of level-`r` points, for `a ∈ K_r`. -/
lemma compress_Kr_coeff (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (f : PartialPerm N) :
    compressU x a f = a f - ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      a h * (ket h - plusState x h) f := by
  rw [compress_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro h hh
  rw [inner_v, Kr_zero_sum r a ha x h (Finset.mem_filter.mp hh).2, mul_zero, sub_zero]

lemma v_coeff_eq_zero (x : Fin N) (h g : PartialPerm N) (hgh : g ≠ h)
    (hsz : size h + 1 ≠ size g ∨ ¬ NotInDom h x) :
    (ket h - plusState x h) g = 0 := by
  rw [v_coeff, if_neg hgh, zero_sub, neg_eq_zero, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro b hb
  rw [if_neg]
  intro hg
  rcases hsz with hs | hd
  · apply hs
    rw [hg, size_addPair h x b ?_ (Finset.mem_filter.mp hb).2]
    by_contra hx
    -- if `x ∈ dom h`, `addPair` is the identity
    have : addPair h x b = h := by simp [addPair, hx]
    rw [this] at hg
    exact hgh hg
  · -- `x ∈ dom h`: then `addPair h x b = h`
    have : addPair h x b = h := by
      have hx : ¬ h x = none := hd
      simp [addPair, hx]
    rw [this] at hg
    exact hgh hg

/-- `C_x a` is supported on levels `r` and `r + 1` for `a ∈ K_r`. -/
lemma compress_Kr_support (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (f : PartialPerm N) (hf : size f ≠ r ∧ size f ≠ r + 1) : compressU x a f = 0 := by
  rw [compress_Kr_coeff r x a ha, Kr_support r a ha f hf.1, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro h hh
  by_cases hhr : size h = r
  · rw [v_coeff_eq_zero x h f (fun e => hf.1 (e ▸ hhr)) (Or.inl (by omega)), mul_zero]
  · rw [Kr_support r a ha h hhr, zero_mul]

/-- On level-`r` points with `x` in the domain, `C_x a = a`. -/
lemma compress_Kr_in (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (f : PartialPerm N) (hf : size f = r) (hx : ¬ NotInDom f x) : compressU x a f = a f := by
  rw [compress_Kr_coeff r x a ha, sub_eq_self]
  apply Finset.sum_eq_zero
  intro h hh
  have hhx := (Finset.mem_filter.mp hh).2
  by_cases hhr : size h = r
  · rw [v_coeff_eq_zero x h f (fun e => hx (e ▸ hhx)) (Or.inl (by omega)), mul_zero]
  · rw [Kr_support r a ha h hhr, zero_mul]

lemma v_coeff_eq_zero' (x : Fin N) (h g : PartialPerm N) (hgh : g ≠ h) (hg : NotInDom g x) :
    (ket h - plusState x h) g = 0 := by
  rw [v_coeff, if_neg hgh, zero_sub, neg_eq_zero, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro b hb
  rw [if_neg]
  intro hgb
  by_cases hx : h x = none
  · have := addPair_apply_self h x b hx (Finset.mem_filter.mp hb).2
    rw [← hgb] at this
    have hg' : g x = none := hg
    rw [hg'] at this
    exact absurd this (by simp)
  · have : addPair h x b = h := by simp [addPair, hx]
    rw [this] at hgb
    exact hgh hgb

lemma v_coeff_self (x : Fin N) (g : PartialPerm N) (hg : NotInDom g x) :
    (ket g - plusState x g) g = 1 := by
  rw [v_coeff, if_pos rfl, sub_eq_self, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro b hb
  rw [if_neg]
  intro hgb
  have hg' : g x = none := hg
  have := addPair_apply_self g x b hg' (Finset.mem_filter.mp hb).2
  rw [← hgb, hg'] at this
  exact absurd this (by simp)

/-- The level-`(r-1)` coefficients of `M_{x,y} a` for `a ∈ K_r`. -/
lemma compM_Kr_low (r : ℕ) (hr : 1 ≤ r) (x y : Fin N) (a : Hil (PartialPerm N))
    (ha : a ∈ Kr N r) (g : PartialPerm N) (hg : size g = r - 1) :
    compM x y a g = if g x = none ∧ g.symm y = none then
      ((Real.sqrt ((freeIm g).card : ℝ) : ℂ))⁻¹ * a (addPair g x y) else 0 := by
  rw [compM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint]
  set u := assertL x y (compressU x a) with hu
  have hu1 : ∀ f, size f ≠ r ∧ size f ≠ r + 1 → u f = 0 := by
    intro f hf
    rw [hu, assertL_coeff, compress_Kr_support r x a ha f hf]
    simp
  have hu2 : ∀ f, size f = r → ¬ NotInDom f x → u f = if f x = some y then a f else 0 := by
    intro f hf hx
    rw [hu, assertL_coeff, compress_Kr_in r x a ha f hf hx]
  rw [compress_coeff, hu1 g (by omega), zero_sub]
  by_cases hgx : NotInDom g x
  · have hgx' : g x = none := hgx
    rw [Finset.sum_eq_single g]
    · rw [v_coeff_self x g hgx, mul_one, inner_v, hu1 g (by omega), zero_sub]
      have e : ∀ b ∈ freeIm g, u (addPair g x b) = if b = y then a (addPair g x b) else 0 := by
        intro b hb
        have hb' := (Finset.mem_filter.mp hb).2
        rw [hu2 (addPair g x b) (by rw [size_addPair g x b hgx' hb']; omega)
          (by unfold NotInDom; rw [addPair_apply_self g x b hgx' hb']; simp),
          addPair_apply_self g x b hgx' hb']
        simp
      rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
      by_cases hy : g.symm y = none
      · have hy' : y ∈ freeIm g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
        rw [if_pos hy', if_pos ⟨hgx', hy⟩]
        ring
      · have hy' : y ∉ freeIm g := fun hm => hy (Finset.mem_filter.mp hm).2
        rw [if_neg hy', if_neg (fun h => hy h.2)]
        ring
    · intro h _ hhg
      rw [v_coeff_eq_zero' x h g (Ne.symm hhg) hgx, mul_zero]
    · intro hg'
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgx⟩ :
        g ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x)) hg'
  · rw [if_neg (fun h => hgx h.1), neg_eq_zero]
    apply Finset.sum_eq_zero
    intro h hh
    have hhx := (Finset.mem_filter.mp hh).2
    have hgh : g ≠ h := fun e => hgx (e ▸ hhx)
    by_cases hs : size h + 1 = size g
    · have hi : inner ℂ (ket h - plusState x h) u = 0 := by
        rw [inner_v, hu1 h (by omega), Finset.sum_eq_zero, mul_zero, sub_zero]
        intro b hb
        have hhx' : h x = none := hhx
        exact hu1 _ (by rw [size_addPair h x b hhx' (Finset.mem_filter.mp hb).2]; omega)
      rw [hi, zero_mul]
    · rw [v_coeff_eq_zero x h g hgh (Or.inl hs), mul_zero]

lemma Hlevel_le_Hle (t : ℕ) : Hlevel N t ≤ Hle N t := by
  cases t with
  | zero => exact le_refl _
  | succ s => exact inf_le_left

lemma Lproj_coeff (j : ℕ) (v : Hil (PartialPerm N)) (g : PartialPerm N) :
    Lproj N j v g = if size g = j then v g else 0 := by
  rw [Lproj, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [levelSet, Finset.mem_filter]


/-! ### Lemma 4.14, part 1: the middle block on `K_r` -/

lemma addPair_inj (h h' : PartialPerm N) (x b b' : Fin N) (hx : h x = none) (hx' : h' x = none)
    (hb : h.symm b = none) (hb' : h'.symm b' = none) (he : addPair h x b = addPair h' x b') :
    h = h' := by
  apply PEquiv.ext
  intro u
  by_cases hu : u = x
  · subst hu; rw [hx, hx']
  · rw [← addPair_apply_ne h x b hx hb u hu, he, addPair_apply_ne h' x b' hx' hb' u hu]

lemma inner_plus (x : Fin N) (h : PartialPerm N) (w : Hil (PartialPerm N)) :
    inner ℂ (plusState x h) w =
      ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * ∑ b ∈ freeIm h, w (addPair h x b) := by
  rw [plusState, inner_smul_left, sum_inner]
  simp only [inner_ket_left]
  congr 1
  rw [map_inv₀, Complex.conj_ofReal]

/-- Closed form of `C_x a` for `a ∈ K_r`. -/
lemma compress_Kr_eq (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    compressU x a = (∑ f ∈ Finset.univ.filter (fun f : PartialPerm N => ¬ NotInDom f x), a f • ket f) +
      ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), a h • plusState x h := by
  rw [compressU_apply]
  have hinner : ∀ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (ket h - plusState x h) a • (ket h - plusState x h) =
        a h • ket h - a h • plusState x h := by
    intro h hh
    rw [inner_v, Kr_zero_sum r a ha x h (Finset.mem_filter.mp hh).2, mul_zero, sub_zero, smul_sub]
  rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib]
  have hsplit : a = (∑ f ∈ Finset.univ.filter (fun f : PartialPerm N => NotInDom f x), a f • ket f) +
      ∑ f ∈ Finset.univ.filter (fun f : PartialPerm N => ¬ NotInDom f x), a f • ket f := by
    conv_lhs => rw [eq_sum_ket a]
    rw [Finset.sum_filter_add_sum_filter_not]
  calc a - ((∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), a h • ket h) -
        ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), a h • plusState x h)
      = ((∑ f ∈ Finset.univ.filter (fun f : PartialPerm N => NotInDom f x), a f • ket f) +
          ∑ f ∈ Finset.univ.filter (fun f : PartialPerm N => ¬ NotInDom f x), a f • ket f) -
        ((∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), a h • ket h) -
          ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), a h • plusState x h) := by
        rw [← hsplit]
    _ = _ := by abel


/-! ### Closed form of `M_{x,y} a` for `a ∈ K_r` -/

lemma mem_freeIm_iff (h : PartialPerm N) (y : Fin N) : y ∈ freeIm h ↔ h.symm y = none := by
  rw [freeIm, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_freeDom_iff (h : PartialPerm N) (u : Fin N) : u ∈ freeDom h ↔ h u = none := by
  rw [freeDom, Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_ndom_iff (h : PartialPerm N) (x : Fin N) :
    h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x) ↔ h x = none := by
  rw [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- `|Y_h|^{-1/2}` as a complex number. -/
noncomputable abbrev kk (h : PartialPerm N) : ℂ := ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹

lemma addPair_ne_of_none (h h' : PartialPerm N) (x z : Fin N) (hx : h x = none)
    (hz : h.symm z = none) (hx' : h' x = none) : addPair h x z ≠ h' := by
  intro e
  have := congrArg (fun g : PartialPerm N => g x) e
  simp only [addPair_apply_self h x z hx hz, hx'] at this
  exact absurd this (by simp)

lemma v_coeff_add (x : Fin N) (h h' : PartialPerm N) (z : Fin N) (hx : h x = none)
    (hz : h.symm z = none) (hx' : h' x = none) :
    (ket h' - plusState x h') (addPair h x z) = if h' = h then -kk h else 0 := by
  rw [v_coeff, if_neg (addPair_ne_of_none h h' x z hx hz hx'), zero_sub]
  by_cases hh : h' = h
  · subst hh
    rw [if_pos rfl, Finset.sum_eq_single z]
    · simp
    · intro b hb hbz
      rw [if_neg]
      intro e
      have := congrArg (fun g : PartialPerm N => g x) e
      simp only [addPair_apply_self h' x z hx hz,
        addPair_apply_self h' x b hx (Finset.mem_filter.mp hb).2] at this
      exact hbz (Option.some.inj this).symm
    · intro hn
      exact absurd ((mem_freeIm_iff h' z).mpr hz) hn
  · rw [if_neg hh, neg_eq_zero, mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro e
    exact hh (addPair_inj h' h x b z hx' hx (Finset.mem_filter.mp hb).2 hz e.symm)

/-- `(C_x a)(h[x ↦ z]) = a(h[x ↦ z]) + |Y_h|^{-1/2} a(h)` for `a ∈ K_r`. -/
lemma compress_Kr_add (r : ℕ) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (z : Fin N) (hx : h x = none) (hz : h.symm z = none) :
    compressU x a (addPair h x z) = a (addPair h x z) + kk h * a h := by
  rw [compress_Kr_coeff r x a ha, Finset.sum_eq_single h]
  · rw [v_coeff_add x h h z hx hz hx, if_pos rfl]; ring
  · intro h' hh' hne
    rw [v_coeff_add x h h' z hx hz (Finset.mem_filter.mp hh').2, if_neg hne, mul_zero]
  · intro hn
    exact absurd ((mem_ndom_iff h x).mpr hx) hn

/-- The inner product `⟨v_h, Q_{x,y} C_x a⟩`. -/
lemma inner_v_w (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (hx : h x = none) :
    inner ℂ (ket h - plusState x h) (assertL x y (compressU x a)) =
      -(kk h * (if h.symm y = none then a (addPair h x y) + kk h * a h else 0)) := by
  rw [inner_v, assertL_coeff, if_neg (by rw [hx]; simp), zero_sub]
  congr 2
  have e : ∀ b ∈ freeIm h, assertL x y (compressU x a) (addPair h x b) =
      if b = y then a (addPair h x b) + kk h * a h else 0 := by
    intro b hb
    have hb' := (Finset.mem_filter.mp hb).2
    rw [assertL_coeff, addPair_apply_self h x b hx hb', compress_Kr_add r x a ha h b hx hb']
    by_cases hby : b = y
    · rw [if_pos (by rw [hby]), if_pos hby]
    · rw [if_neg (fun e => hby (Option.some.inj e)), if_neg hby]
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  by_cases hy : h.symm y = none
  · rw [if_pos ((mem_freeIm_iff h y).mpr hy), if_pos hy]
  · rw [if_neg (fun hm => hy ((mem_freeIm_iff h y).mp hm)), if_neg hy]

lemma compM_apply' (x y : Fin N) (a : Hil (PartialPerm N)) :
    compM x y a = compressU x (assertL x y (compressU x a)) := by
  rw [compM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint]

/-- `(M_y a)(g)` for `x ∉ dom g`. -/
lemma compM_Kr_out (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (g : PartialPerm N) (hg : g x = none) :
    compM x y a g = kk g * (if g.symm y = none then a (addPair g x y) + kk g * a g else 0) := by
  rw [compM_apply', compress_coeff, assertL_coeff, if_neg (by rw [hg]; simp), zero_sub,
    Finset.sum_eq_single g]
  · rw [v_coeff_self x g hg, mul_one, inner_v_w r x y a ha g hg, neg_neg]
  · intro h hh hne
    rw [v_coeff_eq_zero' x h g (Ne.symm hne) hg, mul_zero]
  · intro hn
    exact absurd ((mem_ndom_iff g x).mpr hg) hn

/-- `(M_y a)(h[x ↦ z])` for `x ∉ dom h`, `z ∉ im h`. -/
lemma compM_Kr_in (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (z : Fin N) (hx : h x = none) (hz : h.symm z = none) :
    compM x y a (addPair h x z) =
      ((if z = y then 1 else 0) - (if h.symm y = none then kk h * kk h else 0)) *
        (a (addPair h x y) + kk h * a h) := by
  rw [compM_apply', compress_coeff, assertL_coeff, addPair_apply_self h x z hx hz,
    Finset.sum_eq_single h]
  · rw [v_coeff_add x h h z hx hz hx, if_pos rfl, inner_v_w r x y a ha h hx]
    by_cases hzy : z = y
    · subst hzy
      rw [compress_Kr_add r x a ha h z hx hz]
      simp only [hz, if_true]
      ring
    · rw [if_neg (fun e => hzy (Option.some.inj e)), if_neg hzy]
      by_cases hy : h.symm y = none
      · rw [if_pos hy, if_pos hy]; ring
      · rw [if_neg hy, if_neg hy]; ring
  · intro h' hh' hne
    rw [v_coeff_add x h h' z hx hz (Finset.mem_filter.mp hh').2, if_neg hne, mul_zero]
  · intro hn
    exact absurd ((mem_ndom_iff h x).mpr hx) hn

/-! ### The image-side zero sum on `K_r` -/

lemma card_freeDom (h : PartialPerm N) : (freeDom h).card = N - size h := by
  have e1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N))) (p := fun u => NotInDom h u)
  rw [Finset.card_univ, Fintype.card_fin] at e1
  unfold freeDom size
  omega

lemma symm_mem_freeDom (h : PartialPerm N) (b : Fin N) (hb : h.symm b = none)
    (φ : Equiv.Perm (Fin N)) (hφ : φ ∈ Tset h) : φ.symm b ∈ freeDom h := by
  rw [mem_freeDom_iff]
  by_contra hne
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
  have := (Finset.mem_filter.mp hφ).2 _ v hv
  rw [Equiv.apply_symm_apply] at this
  subst this
  rw [(h.eq_some_iff).mpr hv] at hb
  exact absurd hb (by simp)

lemma Ssum_partition_im (h : PartialPerm N) (b : Fin N) (hb : h.symm b = none) :
    Ssum h = ∑ u ∈ freeDom h, Ssum (addPair h u b) := by
  unfold Ssum
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Equiv.Perm (Fin N) => φ.symm b)
    (t := freeDom h) (fun φ hφ => symm_mem_freeDom h b hb φ hφ)]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : h u = none := (mem_freeDom_iff h u).mp hu
  rw [show (Finset.univ.filter (fun φ : Equiv.Perm (Fin N) =>
      ∀ x y, (addPair h u b) x = some y → φ x = y)) = (Tset h).filter (fun φ => φ u = b) from
      (Tfilter_addPair h u b hu' hb).symm]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext φ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, Equiv.apply_symm_apply]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, Equiv.symm_apply_apply]⟩

lemma card_freeDom_eq (h : PartialPerm N) : (freeDom h).card = (freeIm h).card := by
  rw [card_freeDom, card_freeIm]

lemma size_lt_of_notInIm (h : PartialPerm N) (b : Fin N) (hb : h.symm b = none) : size h < N := by
  have := size_lt_of_notInDom h.symm b hb
  rwa [size_symm] at this

lemma completion_partition_im (h : PartialPerm N) (b : Fin N) (hb : h.symm b = none) :
    ∑ u ∈ freeDom h, completion (addPair h u b) =
      ((Real.sqrt ((freeIm h).card : ℝ) : ℝ) : ℂ) • completion h := by
  have hs := size_lt_of_notInIm h b hb
  have hsz : ∀ u ∈ freeDom h, size (addPair h u b) = size h + 1 := fun u hu =>
    size_addPair h u b ((mem_freeDom_iff h u).mp hu) hb
  have e1 : ∑ u ∈ freeDom h, completion (addPair h u b) =
      ((Real.sqrt ((N - (size h + 1)).factorial : ℝ))⁻¹ : ℂ) • Ssum h := by
    rw [Ssum_partition_im h b hb, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [completion_eq, hsz u hu]
  rw [e1, completion_eq, smul_smul, card_freeIm]
  congr 1
  obtain ⟨k, hk⟩ : ∃ k, N - size h = k + 1 := ⟨N - size h - 1, by omega⟩
  have hk' : N - (size h + 1) = k := by omega
  rw [hk, hk', Nat.factorial_succ]
  push_cast
  have h1 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have h2 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.sqrt_mul h2.le]
  have h3' : ((Real.sqrt ((k : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr h2).ne'
  have h4' : ((Real.sqrt ((k.factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr h1).ne'
  push_cast
  field_simp

lemma Kr_zero_sum_im (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (b : Fin N) (hb : h.symm b = none) :
    ∑ u ∈ freeDom h, a (addPair h u b) = 0 := by
  obtain ⟨ψ, hψ⟩ := Kr_apply r a ha
  simp only [hψ]
  rw [← sum_inner, ← map_sum]
  have hsz : ∀ u ∈ freeDom h, size (addPair h u b) = size h + 1 := fun u hu =>
    size_addPair h u b ((mem_freeDom_iff h u).mp hu) hb
  by_cases hr : size h + 1 = r
  · subst hr
    rw [Gam, ContinuousLinearMap.comp_apply, map_sum]
    have e : ∑ u ∈ freeDom h, synth N (size h + 1) (ket (addPair h u b)) =
        ∑ u ∈ freeDom h, completion (addPair h u b) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [synth_ket, if_pos (hsz u hu)]
    rw [e, completion_partition_im h b hb, map_smul, ProjLevel_completion (size h) h rfl,
      smul_zero, inner_zero_left]
  · rw [map_sum, Finset.sum_eq_zero, inner_zero_left]
    intro u hu
    rw [Gam, ContinuousLinearMap.comp_apply, synth_ket, if_neg (by rw [hsz u hu]; exact hr),
      map_zero]

/-! ### Erasing a point of the domain, and the reparametrisation of `{g : x ∈ dom g}` -/

/-- `g` with the point `x` removed from its domain. -/
def eraseP (g : PartialPerm N) (x : Fin N) : PartialPerm N where
  toFun u := if u = x then none else g u
  invFun v := if g.symm v = some x then none else g.symm v
  inv := by
    intro a v
    show (if g.symm v = some x then none else g.symm v) = some a ↔
      (if a = x then none else g a) = some v
    by_cases h1 : g.symm v = some x
    · rw [if_pos h1]
      by_cases ha : a = x
      · rw [if_pos ha]; simp
      · rw [if_neg ha]
        constructor
        · intro h; exact absurd h (by simp)
        · intro h
          have := (g.eq_some_iff).mpr h
          rw [h1] at this
          exact absurd (Option.some.inj this).symm ha
    · rw [if_neg h1]
      by_cases ha : a = x
      · rw [if_pos ha]
        constructor
        · intro h; rw [ha] at h; exact absurd h h1
        · intro h; exact absurd h (by simp)
      · rw [if_neg ha]
        exact g.eq_some_iff

lemma eraseP_apply (g : PartialPerm N) (x u : Fin N) :
    eraseP g x u = if u = x then none else g u := rfl

lemma eraseP_symm_apply (g : PartialPerm N) (x v : Fin N) :
    (eraseP g x).symm v = if g.symm v = some x then none else g.symm v := rfl

lemma eraseP_x (g : PartialPerm N) (x : Fin N) : eraseP g x x = none := by
  simp [eraseP_apply]

lemma eraseP_symm_val (g : PartialPerm N) (x z : Fin N) (hz : g x = some z) :
    (eraseP g x).symm z = none := by
  rw [eraseP_symm_apply, if_pos ((g.eq_some_iff).mpr hz)]

lemma addPair_eraseP (g : PartialPerm N) (x z : Fin N) (hz : g x = some z) :
    addPair (eraseP g x) x z = g := by
  apply PEquiv.ext
  intro u
  by_cases hu : u = x
  · subst hu
    rw [addPair_apply_self _ _ _ (eraseP_x g u) (eraseP_symm_val g u z hz), hz]
  · rw [addPair_apply_ne _ _ _ (eraseP_x g x) (eraseP_symm_val g x z hz) u hu, eraseP_apply,
      if_neg hu]

lemma eraseP_addPair (h : PartialPerm N) (x z : Fin N) (hx : h x = none) (hz : h.symm z = none) :
    eraseP (addPair h x z) x = h := by
  apply PEquiv.ext
  intro u
  rw [eraseP_apply]
  by_cases hu : u = x
  · rw [if_pos hu, hu, hx]
  · rw [if_neg hu, addPair_apply_ne h x z hx hz u hu]

/-- Every `g` with `x ∈ dom g` is `h[x ↦ z]` for a unique pair `(h, z)`. -/
lemma sum_split_x {M : Type*} [AddCommMonoid M] (x : Fin N) (F : PartialPerm N → M) :
    ∑ g, F g = ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x), F g +
      ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
        ∑ z ∈ freeIm h, F (addPair h x z) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : PartialPerm N => NotInDom g x)]
  congr 1
  rw [Finset.sum_sigma']
  symm
  apply Finset.sum_nbij' (fun p => addPair p.1 x p.2) (fun g => ⟨eraseP g x, (g x).getD x⟩)
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have h1 := (mem_ndom_iff p.1 x).mp hp.1
    have h2 := (mem_freeIm_iff p.1 p.2).mp hp.2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold NotInDom
    rw [addPair_apply_self _ _ _ h1 h2]; simp
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hg' : g x ≠ none := hg.2
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hg'
    rw [Finset.mem_sigma]
    show eraseP g x ∈ _ ∧ (g x).getD x ∈ freeIm (eraseP g x)
    rw [hz, Option.getD_some]
    exact ⟨(mem_ndom_iff _ x).mpr (eraseP_x g x), (mem_freeIm_iff _ z).mpr (eraseP_symm_val g x z hz)⟩
  · intro p hp
    rw [Finset.mem_sigma] at hp
    have h1 := (mem_ndom_iff p.1 x).mp hp.1
    have h2 := (mem_freeIm_iff p.1 p.2).mp hp.2
    show (⟨eraseP (addPair p.1 x p.2) x, ((addPair p.1 x p.2) x).getD x⟩ : (_ : PartialPerm N) × Fin N) = p
    rw [addPair_apply_self _ _ _ h1 h2, Option.getD_some, eraseP_addPair _ _ _ h1 h2]
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hg' : g x ≠ none := hg.2
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.mp hg'
    show addPair (eraseP g x) x ((g x).getD x) = g
    rw [hz, Option.getD_some, addPair_eraseP g x z hz]
  · intro p _
    rfl

/-! ### Coefficients of the incidence maps -/

lemma ket_pair_apply (h g : PartialPerm N) (b b' : Fin N) :
    (ket (h, b') : Hil (PartialPerm N × Fin N)) (g, b) = if h = g ∧ b' = b then 1 else 0 := by
  rw [ket_apply]
  by_cases h1 : h = g ∧ b' = b
  · rw [if_pos (by rw [h1.1, h1.2]), if_pos h1]
  · rw [if_neg (fun e => h1 ⟨(Prod.mk.inj e).1.symm, (Prod.mk.inj e).2.symm⟩), if_neg h1]

lemma sum_ite_const_out {ι : Type*} (s : Finset ι) (p : Prop) [Decidable p] (F : ι → ℂ) :
    ∑ i ∈ s, (if p then F i else 0) = if p then ∑ i ∈ s, F i else 0 := by
  split_ifs <;> simp

lemma Bim_coeff (j : ℕ) (c : Hil (PartialPerm N)) (g : PartialPerm N) (b : Fin N) :
    (Bim N (j + 1) c) (g, b) =
      if size g = j ∧ g.symm b = none then
        (((Real.sqrt ((N : ℝ) - ((j + 1 : ℕ) : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
          ∑ u ∈ freeDom g, c (addPair g u b)
      else 0 := by
  rw [Bim, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ketBra_apply,
    inner_ket_left, sum_apply', PiLp.smul_apply, smul_eq_mul, ket_pair_apply, mul_ite, mul_one,
    mul_zero, ite_and]
  by_cases hg : size g = j
  · rw [Finset.sum_eq_single g]
    · simp only [if_true, sum_ite_const_out]
      rw [Finset.sum_ite_eq']
      simp only [hg, true_and, mem_freeIm_iff, Finset.mul_sum, if_true, ite_true]
    · intro h _ hne
      simp [hne]
    · intro hn
      exact absurd (by simp [levelSet, hg]) hn
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro h hh
    have hne : h ≠ g := by
      rintro rfl
      exact hg (by simpa [levelSet] using hh)
    simp [hne]

lemma Bdom_coeff (j : ℕ) (c : Hil (PartialPerm N)) (g : PartialPerm N) (u : Fin N) :
    (Bdom N (j + 1) c) (g, u) =
      if size g = j ∧ g u = none then
        (((Real.sqrt ((N : ℝ) - ((j + 1 : ℕ) : ℝ) + 1))⁻¹ : ℝ) : ℂ) *
          ∑ b ∈ freeIm g, c (addPair g u b)
      else 0 := by
  rw [Bdom, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ketBra_apply,
    inner_ket_left, sum_apply', PiLp.smul_apply, smul_eq_mul, ket_pair_apply, mul_ite, mul_one,
    mul_zero, ite_and]
  by_cases hg : size g = j
  · rw [Finset.sum_eq_single g]
    · simp only [if_true, sum_ite_const_out]
      rw [Finset.sum_ite_eq']
      simp only [hg, true_and, mem_freeDom_iff, Finset.mul_sum, if_true, ite_true]
    · intro h _ hne
      simp [hne]
    · intro hn
      exact absurd (by simp [levelSet, hg]) hn
  · rw [if_neg hg]
    apply Finset.sum_eq_zero
    intro h hh
    have hne : h ≠ g := by
      rintro rfl
      exact hg (by simpa [levelSet] using hh)
    simp [hne]

/-! ### More `addPair` algebra -/

lemma addPair_symm_self (h : PartialPerm N) (x z : Fin N) (hx : h x = none) (hz : h.symm z = none) :
    (addPair h x z).symm z = some x := by
  rw [PEquiv.eq_some_iff]; exact addPair_apply_self h x z hx hz

lemma addPair_symm_ne (h : PartialPerm N) (x z : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (v : Fin N) (hv : v ≠ z) : (addPair h x z).symm v = h.symm v := by
  rcases hh : h.symm v with _ | w
  · by_contra hne
    obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.mp hne
    have h1 := (PEquiv.eq_some_iff _).mp hw
    by_cases hwx : w = x
    · subst hwx; rw [addPair_apply_self h w z hx hz] at h1; exact hv (Option.some.inj h1).symm
    · rw [addPair_apply_ne h x z hx hz w hwx] at h1
      rw [(PEquiv.eq_some_iff h).mpr h1] at hh; exact absurd hh (by simp)
  · have h1 := (PEquiv.eq_some_iff h).mp hh
    have hwx : w ≠ x := by rintro rfl; rw [hx] at h1; exact absurd h1 (by simp)
    rw [PEquiv.eq_some_iff, addPair_apply_ne h x z hx hz w hwx, h1]

lemma addPair_degen (f : PartialPerm N) (x y : Fin N) (h : ¬ (f x = none ∧ f.symm y = none)) :
    addPair f x y = f := by
  simp [addPair, h]

lemma size_addPair_cases (f : PartialPerm N) (x y : Fin N) :
    size (addPair f x y) = size f ∨ size (addPair f x y) = size f + 1 := by
  by_cases hc : f x = none ∧ f.symm y = none
  · right; exact size_addPair f x y hc.1 hc.2
  · left; rw [addPair_degen f x y hc]

lemma size_le (g : PartialPerm N) : size g ≤ N := by
  unfold size
  calc _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ _
    _ = N := by simp

lemma addPair_comm (h : PartialPerm N) (x z u b : Fin N) (hux : u ≠ x) (hbz : b ≠ z)
    (hx : h x = none) (hz : h.symm z = none) (hu : h u = none) (hb : h.symm b = none) :
    addPair (addPair h x z) u b = addPair (addPair h u b) x z := by
  have hu' : (addPair h x z) u = none := by rw [addPair_apply_ne h x z hx hz u hux, hu]
  have hb' : (addPair h x z).symm b = none := by rw [addPair_symm_ne h x z hx hz b hbz, hb]
  have hx' : (addPair h u b) x = none := by rw [addPair_apply_ne h u b hu hb x hux.symm, hx]
  have hz' : (addPair h u b).symm z = none := by rw [addPair_symm_ne h u b hu hb z hbz.symm, hz]
  apply PEquiv.ext
  intro w
  by_cases hwu : w = u
  · subst hwu
    rw [addPair_apply_self _ _ _ hu' hb', addPair_apply_ne _ _ _ hx' hz' w hux,
      addPair_apply_self _ _ _ hu hb]
  · by_cases hwx : w = x
    · subst hwx
      rw [addPair_apply_ne _ _ _ hu' hb' w hwu, addPair_apply_self _ _ _ hx hz,
        addPair_apply_self _ _ _ hx' hz']
    · rw [addPair_apply_ne _ _ _ hu' hb' w hwu, addPair_apply_ne _ _ _ hx hz w hwx,
        addPair_apply_ne _ _ _ hx' hz' w hwx, addPair_apply_ne _ _ _ hu hb w hwu]

/-! ### The scalar `|Y_g|^{-1/2}` in terms of the level -/

lemma kk_of_size (g : PartialPerm N) (j : ℕ) (hj : size g = j) :
    kk g = (((Real.sqrt ((N : ℝ) - j))⁻¹ : ℝ) : ℂ) := by
  have hle := size_le g
  rw [kk, card_freeIm, Nat.cast_sub hle, hj]
  push_cast; rfl

lemma inv_sqrt_mul_self (t : ℝ) (ht : 0 ≤ t) : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt ht]

/-- `(N - j)^{-1/2}`. -/
noncomputable abbrev ka (N j : ℕ) : ℝ := (Real.sqrt ((N : ℝ) - j))⁻¹

lemma kk_eq_ka (g : PartialPerm N) (j : ℕ) (hj : size g = j) : kk g = ((ka N j : ℝ) : ℂ) :=
  kk_of_size g j hj

lemma s_eq_ka (j : ℕ) :
    (Real.sqrt ((N : ℝ) - ((j + 1 : ℕ) : ℝ) + 1))⁻¹ = ka N j := by
  rw [ka]; congr 2; push_cast; ring

lemma Kr_zero_of_size (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) (g : PartialPerm N)
    (hg : size g ≠ r) : a g = 0 := Kr_support r a ha g hg

lemma a_addPair_zero (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) (f : PartialPerm N)
    (u v : Fin N) (hf : size f = r + 1) : a (addPair f u v) = 0 := by
  apply Kr_support r a ha
  rcases size_addPair_cases f u v with h | h <;> omega

/-! ### Component 0: `B^im_{r+1} L_{r+1} M_y a` -/

lemma comp0_out (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (g : PartialPerm N) (b : Fin N) (hg : size g = r) (hgx : g x = none) (hb : g.symm b = none) :
    (Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (g, b) =
      (((ka N r * ka N r * ((if b = y then 1 else 0) -
        (if g.symm y = none then ka N r * ka N r else 0)) : ℝ) : ℂ)) * a g := by
  rw [Bim_coeff, if_pos ⟨hg, hb⟩, s_eq_ka, Finset.sum_eq_single x]
  · have hs : size (addPair g x b) = r + 1 := by rw [size_addPair g x b hgx hb, hg]
    rw [Lproj_coeff, if_pos hs, compM_Kr_in r x y a ha g b hgx hb, kk_eq_ka g r hg]
    by_cases hy : g.symm y = none
    · rw [Kr_support r a ha (addPair g x y) (by rw [size_addPair g x y hgx hy]; omega), if_pos hy,
        if_pos hy]
      by_cases hby : b = y <;> simp [hby] <;> ring
    · have hby : b ≠ y := by rintro rfl; exact hy hb
      simp [hby, hy]
  · intro u hu hux
    have hu' : g u = none := (mem_freeDom_iff g u).mp hu
    have hs : size (addPair g u b) = r + 1 := by rw [size_addPair g u b hu' hb, hg]
    have hx' : (addPair g u b) x = none := by
      rw [addPair_apply_ne g u b hu' hb x (Ne.symm hux), hgx]
    rw [Lproj_coeff, if_pos hs, compM_Kr_out r x y a ha _ hx',
      Kr_support r a ha (addPair g u b) (by omega), a_addPair_zero r a ha _ x y hs]
    simp
  · intro hn
    exact absurd ((mem_freeDom_iff g x).mpr hgx) hn

lemma addPair_symm_none_iff (h : PartialPerm N) (u b y : Fin N) (hu : h u = none)
    (hb : h.symm b = none) : (addPair h u b).symm y = none ↔ (h.symm y = none ∧ y ≠ b) := by
  by_cases hyb : y = b
  · subst hyb; rw [addPair_symm_self h u y hu hb]; simp
  · rw [addPair_symm_ne h u b hu hb y hyb]; simp [hyb]

lemma freeDom_addPair (h : PartialPerm N) (x z : Fin N) (hx : h x = none) (hz : h.symm z = none) :
    freeDom (addPair h x z) = (freeDom h).erase x := by
  ext u
  rw [Finset.mem_erase, mem_freeDom_iff, mem_freeDom_iff]
  by_cases hux : u = x
  · subst hux; rw [addPair_apply_self h u z hx hz]; simp
  · rw [addPair_apply_ne h x z hx hz u hux]; simp [hux]

lemma freeIm_addPair (h : PartialPerm N) (x z : Fin N) (hx : h x = none) (hz : h.symm z = none) :
    freeIm (addPair h x z) = (freeIm h).erase z := by
  ext v
  rw [Finset.mem_erase, mem_freeIm_iff, mem_freeIm_iff]
  by_cases hvz : v = z
  · subst hvz; rw [addPair_symm_self h x v hx hz]; simp
  · rw [addPair_symm_ne h x z hx hz v hvz]; simp [hvz]

lemma comp0_term (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (z b u : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (hh : size h + 1 = r) (hbz : b ≠ z) (hb : h.symm b = none) (hu : h u = none) (hux : u ≠ x) :
    Lproj N (r + 1) (compM x y a) (addPair (addPair h x z) u b) =
      (((ka N r * ((if z = y then 1 else 0) -
        (if h.symm y = none ∧ y ≠ b then ka N r * ka N r else 0)) : ℝ) : ℂ)) *
        a (addPair h u b) := by
  have hx' : (addPair h u b) x = none := by rw [addPair_apply_ne h u b hu hb x hux.symm, hx]
  have hz' : (addPair h u b).symm z = none := by rw [addPair_symm_ne h u b hu hb z hbz.symm, hz]
  have hs1 : size (addPair h u b) = r := by rw [size_addPair h u b hu hb, hh]
  rw [addPair_comm h x z u b hux hbz hx hz hu hb, Lproj_coeff,
    if_pos (by rw [size_addPair _ x z hx' hz', hs1]), compM_Kr_in r x y a ha _ z hx' hz',
    kk_eq_ka _ r hs1]
  by_cases hy : (addPair h u b).symm y = none
  · rw [Kr_support r a ha (addPair (addPair h u b) x y) (by rw [size_addPair _ x y hx' hy]; omega),
      if_pos hy, if_pos ((addPair_symm_none_iff h u b y hu hb).mp hy)]
    by_cases hzy : z = y <;> simp [hzy] <;> ring
  · have hzy : z ≠ y := by rintro rfl; exact hy hz'
    rw [if_neg hy, if_neg (fun e => hy ((addPair_symm_none_iff h u b y hu hb).mpr e))]
    simp [hzy]

lemma comp0_in (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (z b : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (hh : size h + 1 = r) (hbz : b ≠ z) (hb : h.symm b = none) :
    (Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, b) =
      ((( -(ka N r * ka N r * ((if z = y then 1 else 0) -
        (if h.symm y = none ∧ y ≠ b then ka N r * ka N r else 0))) : ℝ) : ℂ)) *
        a (addPair h x b) := by
  have hs : size (addPair h x z) = r := by rw [size_addPair h x z hx hz, hh]
  have hb' : (addPair h x z).symm b = none := by rw [addPair_symm_ne h x z hx hz b hbz, hb]
  rw [Bim_coeff, if_pos ⟨hs, hb'⟩, s_eq_ka, freeDom_addPair h x z hx hz]
  have e : ∀ u ∈ (freeDom h).erase x,
      Lproj N (r + 1) (compM x y a) (addPair (addPair h x z) u b) =
      (((ka N r * ((if z = y then 1 else 0) -
        (if h.symm y = none ∧ y ≠ b then ka N r * ka N r else 0)) : ℝ) : ℂ)) *
        a (addPair h u b) := by
    intro u hu
    rw [Finset.mem_erase] at hu
    exact comp0_term r x y a ha h z b u hx hz hh hbz hb ((mem_freeDom_iff h u).mp hu.2) hu.1
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum,
    Finset.sum_erase_eq_sub ((mem_freeDom_iff h x).mpr hx), Kr_zero_sum_im r a ha h b hb]
  push_cast; ring

/-! ### Component 1: `B^dom_{r+1} L_{r+1} M_y a` -/

lemma sum_ite_ne_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (y : ι) (F : ι → ℂ) :
    ∑ b ∈ S, (if y ≠ b then F b else 0) = ∑ b ∈ S, F b - (if y ∈ S then F y else 0) := by
  rw [← Finset.sum_ite_eq S y F, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : y = b <;> simp [h]

lemma ka_sq_mul (r : ℕ) (hr : r < N) : ka N r * ka N r * ((N : ℝ) - r) = 1 := by
  have hpos : (0 : ℝ) < (N : ℝ) - r := by
    have : (r : ℝ) < N := by exact_mod_cast hr
    linarith
  rw [ka, inv_sqrt_mul_self _ hpos.le, inv_mul_cancel₀ hpos.ne']

lemma card_freeIm_real (g : PartialPerm N) (r : ℕ) (hg : size g = r) :
    ((freeIm g).card : ℝ) = (N : ℝ) - r := by
  rw [card_freeIm, Nat.cast_sub (size_le g), hg]

lemma comp1_out (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (g : PartialPerm N) (u : Fin N) (hgx : g x = none) :
    (Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (g, u) = 0 := by
  rw [Bdom_coeff]
  split_ifs with hc
  · obtain ⟨hg, hu⟩ := hc
    rw [mul_eq_zero]; right
    by_cases hux : u = x
    · subst hux
      have e : ∀ b ∈ freeIm g, Lproj N (r + 1) (compM u y a) (addPair g u b) =
          (((ka N r * ((if b = y then 1 else 0) -
            (if g.symm y = none then ka N r * ka N r else 0))) : ℝ) : ℂ) * a g := by
        intro b hb
        have hb' := (mem_freeIm_iff g b).mp hb
        have hs : size (addPair g u b) = r + 1 := by rw [size_addPair g u b hgx hb', hg]
        rw [Lproj_coeff, if_pos hs, compM_Kr_in r u y a ha g b hgx hb', kk_eq_ka g r hg]
        by_cases hy : g.symm y = none
        · rw [Kr_support r a ha (addPair g u y) (by rw [size_addPair g u y hgx hy]; omega),
            if_pos hy, if_pos hy]
          by_cases hby : b = y <;> simp [hby] <;> ring
        · have hby : b ≠ y := by rintro rfl; exact hy hb'
          simp [hby, hy]
      rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Complex.ofReal_sum]
      have hr : r < N := by have := size_lt_of_notInDom g u hgx; omega
      have hk := ka_sq_mul (N := N) r hr
      have hc := card_freeIm_real g r hg
      have hsum : ∑ b ∈ freeIm g, ka N r * ((if b = y then 1 else 0) -
          (if g.symm y = none then ka N r * ka N r else 0)) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const,
          nsmul_eq_mul]
        by_cases hy : g.symm y = none
        · rw [if_pos ((mem_freeIm_iff g y).mpr hy), if_pos hy, hc]
          have : ((N : ℝ) - r) * (ka N r * ka N r) = 1 := by linarith
          rw [this]; ring
        · rw [if_neg (fun hm => hy ((mem_freeIm_iff g y).mp hm)), if_neg hy]; simp
      rw [hsum]; simp
    · apply Finset.sum_eq_zero
      intro b hb
      have hb' := (mem_freeIm_iff g b).mp hb
      have hs : size (addPair g u b) = r + 1 := by rw [size_addPair g u b hu hb', hg]
      have hx' : (addPair g u b) x = none := by
        rw [addPair_apply_ne g u b hu hb' x (Ne.symm hux), hgx]
      rw [Lproj_coeff, if_pos hs, compM_Kr_out r x y a ha _ hx',
        Kr_support r a ha (addPair g u b) (by omega), a_addPair_zero r a ha _ x y hs]
      simp
  · rfl

lemma comp1_in (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (z u : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (hh : size h + 1 = r) (hu : h u = none) (hux : u ≠ x) :
    (Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u) =
      if z = y then (((-(ka N r * ka N r * (1 - ka N r * ka N r))) : ℝ) : ℂ) * a (addPair h u y)
      else if h.symm y = none then
        ((ka N r * ka N r * (ka N r * ka N r) : ℝ) : ℂ) * (a (addPair h u z) + a (addPair h u y))
      else 0 := by
  have hs : size (addPair h x z) = r := by rw [size_addPair h x z hx hz, hh]
  have hu' : (addPair h x z) u = none := by rw [addPair_apply_ne h x z hx hz u hux, hu]
  rw [Bdom_coeff, if_pos ⟨hs, hu'⟩, s_eq_ka, freeIm_addPair h x z hx hz]
  have e : ∀ b ∈ (freeIm h).erase z,
      Lproj N (r + 1) (compM x y a) (addPair (addPair h x z) u b) =
      (((ka N r * ((if z = y then 1 else 0) -
        (if h.symm y = none ∧ y ≠ b then ka N r * ka N r else 0)) : ℝ) : ℂ)) *
        a (addPair h u b) := by
    intro b hb
    rw [Finset.mem_erase] at hb
    exact comp0_term r x y a ha h z b u hx hz hh hb.1 ((mem_freeIm_iff h b).mp hb.2) hu hux
  rw [Finset.sum_congr rfl e]
  have hzs := Kr_zero_sum r a ha u h hu
  have hzmem : z ∈ freeIm h := (mem_freeIm_iff h z).mpr hz
  by_cases hzy : z = y
  · subst hzy
    have e2 : ∀ b ∈ (freeIm h).erase z,
        (((ka N r * ((if z = z then 1 else 0) -
          (if h.symm z = none ∧ z ≠ b then ka N r * ka N r else 0)) : ℝ) : ℂ)) *
          a (addPair h u b) = ((ka N r * (1 - ka N r * ka N r) : ℝ) : ℂ) * a (addPair h u b) := by
      intro b hb
      rw [Finset.mem_erase] at hb
      rw [if_pos rfl, if_pos ⟨hz, Ne.symm hb.1⟩]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, Finset.sum_erase_eq_sub hzmem, hzs, if_pos rfl]
    push_cast; ring
  · by_cases hy : h.symm y = none
    · have e2 : ∀ b ∈ (freeIm h).erase z,
          (((ka N r * ((if z = y then 1 else 0) -
            (if h.symm y = none ∧ y ≠ b then ka N r * ka N r else 0)) : ℝ) : ℂ)) *
            a (addPair h u b) =
          if y ≠ b then ((-(ka N r * (ka N r * ka N r)) : ℝ) : ℂ) * a (addPair h u b) else 0 := by
        intro b _
        rw [if_neg hzy]
        by_cases hyb : y = b
        · rw [if_neg (fun hc => hc.2 hyb), if_neg (not_not.mpr hyb)]; simp
        · rw [if_pos ⟨hy, hyb⟩, if_pos hyb]; push_cast; ring
      rw [Finset.sum_congr rfl e2, if_neg hzy, if_pos hy, sum_ite_ne_eq, ← Finset.mul_sum,
        Finset.sum_erase_eq_sub hzmem,
        hzs, if_pos (Finset.mem_erase.mpr ⟨Ne.symm hzy, (mem_freeIm_iff h y).mpr hy⟩)]
      push_cast; ring
    · rw [if_neg hzy, if_neg hzy, if_neg hy]
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun hc => hy hc.1)]
      simp

/-! ### Level-`r` coefficients of `M_y a`, `r = q + 1` -/

lemma c0_term_out (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (g : PartialPerm N) (b : Fin N) (hgx : g x = none) (hg : size g = q) (hb : g.symm b = none) :
    Lproj N (q + 1) (compM x y a) (addPair g x b) =
      ((((if b = y then 1 else 0) - (if g.symm y = none then ka N q * ka N q else 0)) : ℝ) : ℂ) *
        a (addPair g x y) := by
  have hs : size (addPair g x b) = q + 1 := by rw [size_addPair g x b hgx hb, hg]
  rw [Lproj_coeff, if_pos hs, compM_Kr_in (q + 1) x y a ha g b hgx hb, kk_eq_ka g q hg,
    Kr_support (q + 1) a ha g (by omega)]
  by_cases hy : g.symm y = none
  · rw [if_pos hy, if_pos hy]
    by_cases hby : b = y <;> simp [hby]
  · have hby : b ≠ y := by rintro rfl; exact hy hb
    simp [hby, hy]

lemma c0_term_out2 (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (g : PartialPerm N) (b u : Fin N) (hgx : g x = none) (hg : size g = q) (hb : g.symm b = none)
    (hu : g u = none) (hux : u ≠ x) :
    Lproj N (q + 1) (compM x y a) (addPair g u b) =
      (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
        a (addPair g u b) := by
  have hs : size (addPair g u b) = q + 1 := by rw [size_addPair g u b hu hb, hg]
  have hx' : (addPair g u b) x = none := by rw [addPair_apply_ne g u b hu hb x (Ne.symm hux), hgx]
  rw [Lproj_coeff, if_pos hs, compM_Kr_out (q + 1) x y a ha _ hx', kk_eq_ka _ (q + 1) hs]
  by_cases hy : (addPair g u b).symm y = none
  · rw [if_pos hy, Kr_support (q + 1) a ha (addPair (addPair g u b) x y)
      (by rw [size_addPair _ x y hx' hy]; omega), if_pos ((addPair_symm_none_iff g u b y hu hb).mp hy)]
    push_cast; ring
  · rw [if_neg hy, if_neg (fun e => hy ((addPair_symm_none_iff g u b y hu hb).mpr e))]
    simp

lemma c0_term_in (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (h : PartialPerm N) (z b u : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (hh : size h + 1 = q) (hbz : b ≠ z) (hb : h.symm b = none) (hu : h u = none) (hux : u ≠ x) :
    Lproj N (q + 1) (compM x y a) (addPair (addPair h x z) u b) =
      ((((if z = y then 1 else 0) -
        (if h.symm y = none ∧ y ≠ b then ka N q * ka N q else 0)) : ℝ) : ℂ) *
        a (addPair (addPair h x y) u b) := by
  have hx' : (addPair h u b) x = none := by rw [addPair_apply_ne h u b hu hb x hux.symm, hx]
  have hz' : (addPair h u b).symm z = none := by rw [addPair_symm_ne h u b hu hb z hbz.symm, hz]
  have hs1 : size (addPair h u b) = q := by rw [size_addPair h u b hu hb, hh]
  rw [addPair_comm h x z u b hux hbz hx hz hu hb, Lproj_coeff,
    if_pos (by rw [size_addPair _ x z hx' hz', hs1]), compM_Kr_in (q + 1) x y a ha _ z hx' hz',
    kk_eq_ka _ q hs1, Kr_support (q + 1) a ha (addPair h u b) (by omega)]
  by_cases hy : (addPair h u b).symm y = none
  · have hy2 := (addPair_symm_none_iff h u b y hu hb).mp hy
    rw [if_pos hy, if_pos hy2, ← addPair_comm h x y u b hux (Ne.symm hy2.2) hx hy2.1 hu hb]
    by_cases hzy : z = y <;> simp [hzy]
  · have hzy : z ≠ y := by rintro rfl; exact hy hz'
    rw [if_neg hy, if_neg (fun e => hy ((addPair_symm_none_iff h u b y hu hb).mpr e))]
    simp [hzy]

/-! ### Component 2: `B^im_r L_r M_y a`, `r = q + 1` -/

lemma comp2_out (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (g : PartialPerm N) (b : Fin N) (hg : size g = q) (hgx : g x = none) (hb : g.symm b = none) :
    (Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, b) =
      ((ka N q : ℝ) : ℂ) * (((((if b = y then 1 else 0) -
          (if g.symm y = none then ka N q * ka N q else 0)) : ℝ) : ℂ) * a (addPair g x y) -
        (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
          a (addPair g x b)) := by
  rw [Bim_coeff, if_pos ⟨hg, hb⟩, s_eq_ka, ← Finset.add_sum_erase _ _ ((mem_freeDom_iff g x).mpr hgx),
    c0_term_out q x y a ha g b hgx hg hb]
  have e : ∀ u ∈ (freeDom g).erase x, Lproj N (q + 1) (compM x y a) (addPair g u b) =
      (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
        a (addPair g u b) := by
    intro u hu
    rw [Finset.mem_erase] at hu
    exact c0_term_out2 q x y a ha g b u hgx hg hb ((mem_freeDom_iff g u).mp hu.2) hu.1
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Finset.sum_erase_eq_sub ((mem_freeDom_iff g x).mpr hgx),
    Kr_zero_sum_im (q + 1) a ha g b hb]
  ring

lemma comp2_in (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (h : PartialPerm N) (z b : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (hh : size h + 1 = q) (hbz : b ≠ z) (hb : h.symm b = none) :
    (Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (addPair h x z, b) = 0 := by
  have hs : size (addPair h x z) = q := by rw [size_addPair h x z hx hz, hh]
  have hb' : (addPair h x z).symm b = none := by rw [addPair_symm_ne h x z hx hz b hbz, hb]
  rw [Bim_coeff, if_pos ⟨hs, hb'⟩, freeDom_addPair h x z hx hz, mul_eq_zero]
  right
  have e : ∀ u ∈ (freeDom h).erase x,
      Lproj N (q + 1) (compM x y a) (addPair (addPair h x z) u b) =
      ((((if z = y then 1 else 0) -
        (if h.symm y = none ∧ y ≠ b then ka N q * ka N q else 0)) : ℝ) : ℂ) *
        a (addPair (addPair h x y) u b) := by
    intro u hu
    rw [Finset.mem_erase] at hu
    exact c0_term_in q x y a ha h z b u hx hz hh hbz hb ((mem_freeDom_iff h u).mp hu.2) hu.1
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum]
  by_cases hy : h.symm y = none ∧ y ≠ b
  · rw [← freeDom_addPair h x y hx hy.1,
      Kr_zero_sum_im (q + 1) a ha _ b (by rw [addPair_symm_ne h x y hx hy.1 b (Ne.symm hy.2), hb])]
    simp
  · have hzy : z ≠ y := by
      rintro rfl
      exact hy ⟨hz, fun e => hbz e.symm⟩
    rw [if_neg hzy, if_neg hy]
    simp

/-! ### Component 3: `B^dom_r L_r M_y a`, `r = q + 1` -/

lemma comp3_out (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (g : PartialPerm N) (u : Fin N) (hg : size g = q) (hgx : g x = none) (hu : g u = none) :
    (Bdom N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, u) =
      if u = x then 0 else if g.symm y = none then
        ((-(ka N q * (ka N (q + 1) * ka N (q + 1))) : ℝ) : ℂ) * a (addPair g u y) else 0 := by
  rw [Bdom_coeff, if_pos ⟨hg, hu⟩, s_eq_ka]
  by_cases hux : u = x
  · subst hux
    rw [if_pos rfl, mul_eq_zero]; right
    have e : ∀ b ∈ freeIm g, Lproj N (q + 1) (compM u y a) (addPair g u b) =
        ((((if b = y then 1 else 0) - (if g.symm y = none then ka N q * ka N q else 0)) : ℝ) : ℂ) *
          a (addPair g u y) := fun b hb =>
      c0_term_out q u y a ha g b hgx hg ((mem_freeIm_iff g b).mp hb)
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, ← Complex.ofReal_sum, mul_eq_zero]; left
    have hr : q < N := by have := size_lt_of_notInDom g u hgx; omega
    have hk := ka_sq_mul (N := N) q hr
    have hc := card_freeIm_real g q hg
    have hsum : ∑ b ∈ freeIm g, ((if b = y then (1 : ℝ) else 0) -
        (if g.symm y = none then ka N q * ka N q else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
      by_cases hy : g.symm y = none
      · rw [if_pos ((mem_freeIm_iff g y).mpr hy), if_pos hy, hc]; linarith
      · rw [if_neg (fun hm => hy ((mem_freeIm_iff g y).mp hm)), if_neg hy]; simp
    rw [hsum]; simp
  · rw [if_neg hux]
    have e : ∀ b ∈ freeIm g, Lproj N (q + 1) (compM x y a) (addPair g u b) =
        (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
          a (addPair g u b) := fun b hb =>
      c0_term_out2 q x y a ha g b u hgx hg ((mem_freeIm_iff g b).mp hb) hu hux
    rw [Finset.sum_congr rfl e]
    by_cases hy : g.symm y = none
    · rw [if_pos hy]
      have e2 : ∀ b ∈ freeIm g,
          (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
            a (addPair g u b) =
          if y ≠ b then ((ka N (q + 1) * ka N (q + 1) : ℝ) : ℂ) * a (addPair g u b) else 0 := by
        intro b _
        by_cases hyb : y = b
        · rw [if_neg (fun hc => hc.2 hyb), if_neg (not_not.mpr hyb)]; simp
        · rw [if_pos ⟨hy, hyb⟩, if_pos hyb]
      rw [Finset.sum_congr rfl e2, sum_ite_ne_eq, ← Finset.mul_sum, Kr_zero_sum (q + 1) a ha u g hu,
        if_pos ((mem_freeIm_iff g y).mpr hy)]
      push_cast; ring
    · rw [if_neg hy, mul_eq_zero]; right
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun hc => hy hc.1)]; simp

lemma comp3_in (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (h : PartialPerm N) (z u : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (hh : size h + 1 = q) (hu : h u = none) (hux : u ≠ x) :
    (Bdom N (q + 1) (Lproj N (q + 1) (compM x y a))) (addPair h x z, u) =
      if z = y then 0 else if h.symm y = none then
        ((ka N q * (ka N q * ka N q) : ℝ) : ℂ) * a (addPair (addPair h x y) u z) else 0 := by
  have hs : size (addPair h x z) = q := by rw [size_addPair h x z hx hz, hh]
  have hu' : (addPair h x z) u = none := by rw [addPair_apply_ne h x z hx hz u hux, hu]
  rw [Bdom_coeff, if_pos ⟨hs, hu'⟩, s_eq_ka, freeIm_addPair h x z hx hz]
  have e : ∀ b ∈ (freeIm h).erase z,
      Lproj N (q + 1) (compM x y a) (addPair (addPair h x z) u b) =
      ((((if z = y then 1 else 0) -
        (if h.symm y = none ∧ y ≠ b then ka N q * ka N q else 0)) : ℝ) : ℂ) *
        a (addPair (addPair h x y) u b) := by
    intro b hb
    rw [Finset.mem_erase] at hb
    exact c0_term_in q x y a ha h z b u hx hz hh hb.1 ((mem_freeIm_iff h b).mp hb.2) hu hux
  rw [Finset.sum_congr rfl e]
  by_cases hzy : z = y
  · subst hzy
    have hu2 : (addPair h x z) u = none := hu'
    have e2 : ∀ b ∈ (freeIm h).erase z,
        ((((if z = z then 1 else 0) -
          (if h.symm z = none ∧ z ≠ b then ka N q * ka N q else 0)) : ℝ) : ℂ) *
          a (addPair (addPair h x z) u b) =
        ((1 - ka N q * ka N q : ℝ) : ℂ) * a (addPair (addPair h x z) u b) := by
      intro b hb
      rw [Finset.mem_erase] at hb
      rw [if_pos rfl, if_pos ⟨hz, Ne.symm hb.1⟩]
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, ← freeIm_addPair h x z hx hz,
      Kr_zero_sum (q + 1) a ha u _ hu2, if_pos rfl]
    simp
  · by_cases hy : h.symm y = none
    · have hu2 : (addPair h x y) u = none := by rw [addPair_apply_ne h x y hx hy u hux, hu]
      have hzs := Kr_zero_sum (q + 1) a ha u _ hu2
      rw [freeIm_addPair h x y hx hy] at hzs
      have hymem : y ∈ freeIm h := (mem_freeIm_iff h y).mpr hy
      have hzmem : z ∈ freeIm h := (mem_freeIm_iff h z).mpr hz
      have e2 : ∀ b ∈ (freeIm h).erase z,
          ((((if z = y then 1 else 0) -
            (if h.symm y = none ∧ y ≠ b then ka N q * ka N q else 0)) : ℝ) : ℂ) *
            a (addPair (addPair h x y) u b) =
          if y ≠ b then ((-(ka N q * ka N q)) : ℝ) * a (addPair (addPair h x y) u b) else 0 := by
        intro b _
        rw [if_neg hzy]
        by_cases hyb : y = b
        · rw [if_neg (fun hc => hc.2 hyb), if_neg (not_not.mpr hyb)]; simp
        · rw [if_pos ⟨hy, hyb⟩, if_pos hyb]; push_cast; ring
      rw [Finset.sum_congr rfl e2, sum_ite_ne_eq, ← Finset.mul_sum,
        if_pos (Finset.mem_erase.mpr ⟨Ne.symm hzy, hymem⟩), if_neg hzy, if_pos hy]
      have hS : ∑ b ∈ (freeIm h).erase z, a (addPair (addPair h x y) u b) =
          a (addPair (addPair h x y) u y) - a (addPair (addPair h x y) u z) := by
        have e1 := Finset.add_sum_erase _ (fun b => a (addPair (addPair h x y) u b)) hymem
        have e2 := Finset.add_sum_erase _ (fun b => a (addPair (addPair h x y) u b)) hzmem
        rw [hzs, add_zero] at e1
        rw [← e1] at e2
        linear_combination e2
      rw [hS]
      push_cast; ring
    · rw [if_neg hzy, if_neg hzy, if_neg hy, mul_eq_zero]; right
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg (fun hc => hy hc.1)]; simp

/-! ### Square functions from vector inequalities -/

section SqFun

variable {I X Z : Type*} [Fintype I] [Fintype X] [Fintype Z]

lemma opNorm_le_of_sq {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (S : E →L[ℂ] F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v, ‖S v‖ ^ 2 ≤ C * ‖v‖ * ‖S v‖) : ‖S‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  have h1 := h v
  by_cases h0 : ‖S v‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖S v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

lemma Col_sq_le (T : I → Hil X →L[ℂ] Hil Z) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v, ∑ y, ‖T y v‖ ^ 2 ≤ C * ‖v‖ ^ 2) : Col T ^ 2 ≤ C := by
  rw [Col, Real.sq_sqrt (norm_nonneg _)]
  apply opNorm_le_of_sq _ C hC
  intro v
  set S := ∑ y, (ContinuousLinearMap.adjoint (T y)).comp (T y)
  have e : ‖S v‖ ^ 2 = ∑ y, (inner ℂ (T y v) (T y (S v))).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have hS : S v = ∑ y, (ContinuousLinearMap.adjoint (T y)) (T y v) := by
      rw [ContinuousLinearMap.sum_apply]; rfl
    have : inner ℂ (S v) (S v) = ∑ y, inner ℂ (T y v) (T y (S v)) := by
      nth_rewrite 1 [hS]
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro y _
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [this, map_sum]; rfl
  rw [e]
  have hcs : ∑ y, (inner ℂ (T y v) (T y (S v))).re ≤
      ∑ y, ‖T y v‖ * ‖T y (S v)‖ := by
    apply Finset.sum_le_sum
    intro y _
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖T y v‖) (fun y => ‖T y (S v)‖)
  have h1 := h v
  have h2 := h (S v)
  have hA : 0 ≤ ∑ y, ‖T y v‖ * ‖T y (S v)‖ := Finset.sum_nonneg (fun y _ => by positivity)
  have : (∑ y, ‖T y v‖ * ‖T y (S v)‖) ^ 2 ≤ (C * ‖v‖ * ‖S v‖) ^ 2 := by
    calc _ ≤ (∑ y, ‖T y v‖ ^ 2) * ∑ y, ‖T y (S v)‖ ^ 2 := hsq
      _ ≤ (C * ‖v‖ ^ 2) * (C * ‖S v‖ ^ 2) := by
          apply mul_le_mul h1 h2 (Finset.sum_nonneg (fun y _ => by positivity)) (by positivity)
      _ = (C * ‖v‖ * ‖S v‖) ^ 2 := by ring
  have hB : 0 ≤ C * ‖v‖ * ‖S v‖ := by positivity
  have := (pow_le_pow_iff_left₀ hA hB two_ne_zero).mp this
  linarith

lemma Row_sq_le (T : I → Hil X →L[ℂ] Hil Z) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ v : I → Hil X, ‖∑ y, T y (v y)‖ ^ 2 ≤ C * ∑ y, ‖v y‖ ^ 2) : Row T ^ 2 ≤ C := by
  rw [Row, Real.sq_sqrt (norm_nonneg _)]
  apply opNorm_le_of_sq _ C hC
  intro w
  set R := ∑ y, (T y).comp (ContinuousLinearMap.adjoint (T y))
  have hR : R w = ∑ y, T y ((ContinuousLinearMap.adjoint (T y)) w) := by
    rw [ContinuousLinearMap.sum_apply]; rfl
  have h1 := h (fun y => (ContinuousLinearMap.adjoint (T y)) w)
  rw [← hR] at h1
  have h2 : ∑ y, ‖(ContinuousLinearMap.adjoint (T y)) w‖ ^ 2 = (inner ℂ w (R w)).re := by
    rw [hR, inner_sum, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h3 : (inner ℂ w (R w)).re ≤ ‖w‖ * ‖R w‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [h2] at h1
  nlinarith

end SqFun

/-! ### Norm bookkeeping -/

lemma norm_sq_eq_sum' {X : Type*} [Fintype X] (v : Hil X) : ‖v‖ ^ 2 = ∑ p, ‖v p‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq v

lemma norm_sq_pair (v : Hil (PartialPerm N × Fin N)) :
    ‖v‖ ^ 2 = ∑ g, ∑ b, ‖v (g, b)‖ ^ 2 := by
  rw [norm_sq_eq_sum', Fintype.sum_prod_type]

lemma norm_sq_split (x : Fin N) (a : Hil (PartialPerm N)) :
    ‖a‖ ^ 2 = ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x), ‖a g‖ ^ 2 +
      ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
        ∑ z ∈ freeIm h, ‖a (addPair h x z)‖ ^ 2 := by
  rw [norm_sq_eq_sum', sum_split_x x (fun g => ‖a g‖ ^ 2)]

lemma norm_ofReal_mul_sq (φ : ℝ) (w : ℂ) : ‖((φ : ℝ) : ℂ) * w‖ ^ 2 = φ ^ 2 * ‖w‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

lemma sum_sq_delta {α : Type*} [DecidableEq α] (S : Finset α) (y : α) (c : ℝ) :
    ∑ z ∈ S, ((if z = y then (1 : ℝ) else 0) - c) ^ 2 =
      (if y ∈ S then 1 - 2 * c else 0) + S.card * c ^ 2 := by
  have e : ∀ z ∈ S, ((if z = y then (1 : ℝ) else 0) - c) ^ 2 =
      (if z = y then 1 - 2 * c else 0) + c ^ 2 := by
    intro z _
    by_cases hz : z = y <;> simp [hz] <;> ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const,
    nsmul_eq_mul]

lemma card_freeIm_erase_real (h : PartialPerm N) (z : Fin N) (hz : z ∈ freeIm h) (r : ℕ)
    (hh : size h + 1 = r) : (((freeIm h).erase z).card : ℝ) = (N : ℝ) - r := by
  rw [Finset.card_erase_of_mem hz, card_freeIm]
  have h1 : size h < N := size_lt_of_notInIm h z ((mem_freeIm_iff h z).mp hz)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (size_le h)]
  push_cast; rw [← hh]; push_cast; ring

lemma sum_erase_swap {α : Type*} [DecidableEq α] (Y : Finset α) (F : α → α → ℝ) :
    ∑ z ∈ Y, ∑ b ∈ Y.erase z, F z b = ∑ b ∈ Y, ∑ z ∈ Y.erase b, F z b := by
  have e1 : ∀ z, ∑ b ∈ Y.erase z, F z b = ∑ b ∈ Y, if b ≠ z then F z b else 0 := by
    intro z; rw [← Finset.sum_filter, Finset.filter_ne']
  have e2 : ∀ b, ∑ z ∈ Y.erase b, F z b = ∑ z ∈ Y, if z ≠ b then F z b else 0 := by
    intro b; rw [← Finset.sum_filter, Finset.filter_ne']
  simp only [e1, e2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _; apply Finset.sum_congr rfl; intro z _
  by_cases h : z = b
  · subst h; simp
  · rw [if_pos (Ne.symm h), if_pos h]

lemma t_facts (r : ℕ) (hr : r < N) :
    0 ≤ ka N r * ka N r ∧ ka N r * ka N r ≤ 1 ∧ ((N : ℝ) - r) * (ka N r * ka N r) = 1 := by
  have hk := ka_sq_mul (N := N) r hr
  have hpos : (1 : ℝ) ≤ (N : ℝ) - r := by
    have : ((r + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hr
    push_cast at this; linarith
  have h0 : 0 ≤ ka N r * ka N r := mul_self_nonneg _
  refine ⟨h0, ?_, by linarith⟩
  nlinarith

/-! ### Component 0: the per-`y` bound -/

lemma comp0_partA (r : ℕ) (hr : r < N) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (g : PartialPerm N) (hgx : g x = none) :
    ∑ b, ‖(Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (g, b)‖ ^ 2 ≤
      (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) * ‖a g‖ ^ 2 := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  set t := ka N r * ka N r with ht
  by_cases hg : size g = r
  · have e : ∀ b, ‖(Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (g, b)‖ ^ 2 =
        if b ∈ freeIm g then
          (t * ((if b = y then 1 else 0) - (if g.symm y = none then t else 0))) ^ 2 * ‖a g‖ ^ 2
        else 0 := by
      intro b
      by_cases hb : g.symm b = none
      · rw [if_pos ((mem_freeIm_iff g b).mpr hb), comp0_out r x y a ha g b hg hgx hb,
          norm_ofReal_mul_sq]
      · rw [if_neg (fun hm => hb ((mem_freeIm_iff g b).mp hm)), Bim_coeff,
          if_neg (fun c => hb c.2)]
        simp
    rw [Finset.sum_congr rfl (fun b _ => e b), Finset.sum_ite_mem, Finset.univ_inter]
    have e2 : ∀ b ∈ freeIm g,
        (t * ((if b = y then 1 else 0) - (if g.symm y = none then t else 0))) ^ 2 * ‖a g‖ ^ 2 =
        t ^ 2 * ‖a g‖ ^ 2 * ((if b = y then 1 else 0) - (if g.symm y = none then t else 0)) ^ 2 := by
      intro b _; ring
    rw [Finset.sum_congr rfl e2, ← Finset.mul_sum, sum_sq_delta, card_freeIm_real g r hg]
    have hag : 0 ≤ ‖a g‖ ^ 2 := by positivity
    by_cases hy : g.symm y = none
    · rw [if_pos ((mem_freeIm_iff g y).mpr hy), if_pos hy]
      have : (1 - 2 * t) + ((N : ℝ) - r) * t ^ 2 = 1 - t := by
        have : ((N : ℝ) - r) * t ^ 2 = t := by rw [sq, ← mul_assoc, tm, one_mul]
        linarith
      rw [this]; apply le_of_eq; ring
    · rw [if_neg (fun hm => hy ((mem_freeIm_iff g y).mp hm)), if_neg hy]
      have : (0 : ℝ) + ((N : ℝ) - r) * 0 ^ 2 = 0 := by ring
      rw [this, mul_zero]
      have : 0 ≤ 1 - t := by linarith
      positivity
  · have e : ∀ b, ‖(Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (g, b)‖ ^ 2 = 0 := by
      intro b; rw [Bim_coeff, if_neg (fun c => hg c.1)]; simp
    rw [Finset.sum_congr rfl (fun b _ => e b), Finset.sum_const_zero]
    have : 0 ≤ 1 - t := by linarith
    positivity

lemma comp0_partB (r : ℕ) (hr : r < N) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (hx : h x = none) :
    ∑ z ∈ freeIm h, ∑ b, ‖(Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, b)‖ ^ 2 ≤
      (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) *
        ∑ b ∈ freeIm h, ‖a (addPair h x b)‖ ^ 2 := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  set t := ka N r * ka N r with ht
  have h1t : 0 ≤ 1 - t := by linarith
  by_cases hh : size h + 1 = r
  · have e : ∀ z ∈ freeIm h, ∀ b,
        ‖(Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, b)‖ ^ 2 =
        if b ∈ (freeIm h).erase z then
          (t * ((if z = y then 1 else 0) - (if h.symm y = none ∧ y ≠ b then t else 0))) ^ 2 *
            ‖a (addPair h x b)‖ ^ 2
        else 0 := by
      intro z hz b
      have hz' := (mem_freeIm_iff h z).mp hz
      by_cases hb : b ∈ (freeIm h).erase z
      · rw [if_pos hb]
        rw [Finset.mem_erase] at hb
        rw [comp0_in r x y a ha h z b hx hz' hh hb.1 ((mem_freeIm_iff h b).mp hb.2),
          norm_ofReal_mul_sq]
        ring
      · rw [if_neg hb, Bim_coeff, if_neg]
        · simp
        · rintro ⟨_, hc⟩
          rw [addPair_symm_none_iff h x z b hx hz'] at hc
          exact hb (Finset.mem_erase.mpr ⟨hc.2, (mem_freeIm_iff h b).mpr hc.1⟩)
    have e1 : ∀ z ∈ freeIm h,
        ∑ b, ‖(Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, b)‖ ^ 2 =
        ∑ b ∈ (freeIm h).erase z,
          (t * ((if z = y then 1 else 0) - (if h.symm y = none ∧ y ≠ b then t else 0))) ^ 2 *
            ‖a (addPair h x b)‖ ^ 2 := by
      intro z hz
      rw [Finset.sum_congr rfl (fun b _ => e z hz b), Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_congr rfl e1, sum_erase_swap, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro b hb
    have e3 : ∀ z ∈ (freeIm h).erase b,
        (t * ((if z = y then 1 else 0) - (if h.symm y = none ∧ y ≠ b then t else 0))) ^ 2 *
          ‖a (addPair h x b)‖ ^ 2 =
        t ^ 2 * ‖a (addPair h x b)‖ ^ 2 *
          ((if z = y then 1 else 0) - (if h.symm y = none ∧ y ≠ b then t else 0)) ^ 2 := by
      intro z _; ring
    rw [Finset.sum_congr rfl e3, ← Finset.mul_sum, sum_sq_delta,
      card_freeIm_erase_real h b hb r hh]
    have hab : 0 ≤ ‖a (addPair h x b)‖ ^ 2 := by positivity
    by_cases hy : h.symm y = none ∧ y ≠ b
    · rw [if_pos (Finset.mem_erase.mpr ⟨hy.2, (mem_freeIm_iff h y).mpr hy.1⟩), if_pos hy]
      have : (1 - 2 * t) + ((N : ℝ) - r) * t ^ 2 = 1 - t := by
        have : ((N : ℝ) - r) * t ^ 2 = t := by rw [sq, ← mul_assoc, tm, one_mul]
        linarith
      rw [this]; apply le_of_eq; ring
    · rw [if_neg hy, if_neg]
      · have : (0 : ℝ) + ((N : ℝ) - r) * 0 ^ 2 = 0 := by ring
        rw [this, mul_zero]; positivity
      · intro hm
        rw [Finset.mem_erase] at hm
        exact hy ⟨(mem_freeIm_iff h y).mp hm.2, hm.1⟩
  · have e : ∀ z ∈ freeIm h, ∀ b,
        ‖(Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, b)‖ ^ 2 = 0 := by
      intro z hz b
      rw [Bim_coeff, if_neg]
      · simp
      · rintro ⟨hs, _⟩
        rw [size_addPair h x z hx ((mem_freeIm_iff h z).mp hz)] at hs
        exact hh hs
    rw [Finset.sum_congr rfl (fun z hz => Finset.sum_congr rfl (fun b _ => e z hz b))]
    simp only [Finset.sum_const_zero]
    apply mul_nonneg (by positivity) (Finset.sum_nonneg (fun b _ => by positivity))

lemma comp0_bound (r : ℕ) (hr : r < N) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ‖Bim N (r + 1) (Lproj N (r + 1) (compM x y a))‖ ^ 2 ≤
      (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) * ‖a‖ ^ 2 := by
  rw [norm_sq_pair, sum_split_x x (fun g => ∑ b, ‖_‖ ^ 2), norm_sq_split x a, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro g hg
    exact comp0_partA r hr x y a ha g ((mem_ndom_iff g x).mp hg)
  · apply Finset.sum_le_sum
    intro h hh
    exact comp0_partB r hr x y a ha h ((mem_ndom_iff h x).mp hh)

/-! ### Counting lemmas -/

lemma count_fiber (u y : Fin N) (w : PartialPerm N → ℝ) :
    ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
      (if h.symm y = none then w (addPair h u y) else 0) =
    ∑ g, if g u = some y then w g else 0 := by
  rw [sum_split_x u (fun g => if g u = some y then w g else 0)]
  have e1 : ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g u),
      (if g u = some y then w g else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro g hg
    rw [if_neg]; rw [(mem_ndom_iff g u).mp hg]; simp
  rw [e1, zero_add]
  apply Finset.sum_congr rfl
  intro h hh
  have hu := (mem_ndom_iff h u).mp hh
  have e2 : ∀ z ∈ freeIm h, (if (addPair h u z) u = some y then w (addPair h u z) else 0) =
      if z = y then w (addPair h u z) else 0 := by
    intro z hz
    rw [addPair_apply_self h u z hu ((mem_freeIm_iff h z).mp hz)]
    simp
  rw [Finset.sum_congr rfl e2, Finset.sum_ite_eq']
  by_cases hy : h.symm y = none
  · rw [if_pos hy, if_pos ((mem_freeIm_iff h y).mpr hy)]
  · rw [if_neg hy, if_neg (fun hm => hy ((mem_freeIm_iff h y).mp hm))]

lemma count_one (y : Fin N) (w : PartialPerm N → ℝ) (hw : ∀ g, 0 ≤ w g) :
    ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
      (if h.symm y = none then w (addPair h u y) else 0) ≤ ∑ g, w g := by
  simp only [count_fiber]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro g _
  rcases hg : g.symm y with _ | u0
  · have : ∀ u, ¬ g u = some y := by
      intro u hu; rw [(g.eq_some_iff).mpr hu] at hg; exact absurd hg (by simp)
    simp [this, hw g]
  · have e : ∀ u, (if g u = some y then w g else 0) = if u0 = u then w g else 0 := by
      intro u
      by_cases hu : u0 = u
      · subst hu; rw [if_pos ((g.eq_some_iff).mp hg), if_pos rfl]
      · rw [if_neg hu, if_neg]
        intro e
        rw [(g.eq_some_iff).mpr e] at hg
        exact hu (Option.some.inj hg).symm
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true, le_refl]

lemma count_size (w : PartialPerm N → ℝ) :
    ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
      ∑ z ∈ freeIm h, w (addPair h u z) = ∑ g, (size g : ℝ) * w g := by
  have e : ∀ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
      ∑ z ∈ freeIm h, w (addPair h u z) = ∑ g, if NotInDom g u then 0 else w g := by
    intro u
    have := sum_split_x u (fun g => if NotInDom g u then 0 else w g)
    rw [this]
    have e1 : ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g u),
        (if NotInDom g u then 0 else w g) = 0 := by
      apply Finset.sum_eq_zero; intro g hg; rw [if_pos (Finset.mem_filter.mp hg).2]
    rw [e1, zero_add]
    apply Finset.sum_congr rfl
    intro h hh
    apply Finset.sum_congr rfl
    intro z hz
    rw [if_neg]
    unfold NotInDom
    rw [addPair_apply_self h u z ((mem_ndom_iff h u).mp hh) ((mem_freeIm_iff h z).mp hz)]
    simp
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun u => NotInDom g u)]
  simp only [Finset.sum_filter]
  have e2 : ∑ u, (if NotInDom g u then (if NotInDom g u then (0 : ℝ) else w g) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro u _; split_ifs <;> rfl
  rw [e2, add_zero]
  have e3 : ∑ u, (if ¬ NotInDom g u then (if NotInDom g u then (0 : ℝ) else w g) else 0) =
      ∑ u ∈ Finset.univ.filter (fun u => ¬ NotInDom g u), w g := by
    rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro u _; split_ifs <;> rfl
  rw [e3, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma Kr_size_sum (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ∑ g, (size g : ℝ) * ‖a g‖ ^ 2 = r * ‖a‖ ^ 2 := by
  rw [norm_sq_eq_sum', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  by_cases hg : size g = r
  · rw [hg]
  · rw [Kr_support r a ha g hg]; simp

lemma norm_add_sq_le' (p q : ℂ) : ‖p + q‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  have := norm_add_le p q
  have h0 : 0 ≤ ‖p + q‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), norm_nonneg p, norm_nonneg q]

/-! ### Component 1 bounds -/

lemma comp1_pb (r : ℕ) (hr : r < N) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (z u : Fin N) (hx : h x = none) (hz : h.symm z = none)
    (hh : size h + 1 = r) :
    ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 ≤
      if h u = none then
        (if z = y then (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 *
            ‖a (addPair h u z)‖ ^ 2 else 0) +
        (if z ≠ y ∧ h.symm y = none then 2 * (ka N r * ka N r) ^ 4 *
            (‖a (addPair h u z)‖ ^ 2 + ‖a (addPair h u y)‖ ^ 2) else 0)
      else 0 := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  by_cases hu : h u = none
  · rw [if_pos hu]
    have hnn : 0 ≤ (if z = y then (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 *
            ‖a (addPair h u z)‖ ^ 2 else 0) +
        (if z ≠ y ∧ h.symm y = none then 2 * (ka N r * ka N r) ^ 4 *
            (‖a (addPair h u z)‖ ^ 2 + ‖a (addPair h u y)‖ ^ 2) else 0) := by
      apply add_nonneg <;> split_ifs <;> positivity
    by_cases hux : u = x
    · subst hux
      rw [Bdom_coeff, if_neg]
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; exact hnn
      · rintro ⟨_, hc⟩
        rw [addPair_apply_self h u z hx hz] at hc; exact absurd hc (by simp)
    · rw [comp1_in r x y a ha h z u hx hz hh hu hux]
      by_cases hzy : z = y
      · subst hzy
        rw [if_pos rfl, if_pos rfl, if_neg (fun c => c.1 rfl), add_zero, norm_ofReal_mul_sq]
        apply le_of_eq; ring
      · rw [if_neg hzy, if_neg hzy, zero_add]
        by_cases hy : h.symm y = none
        · rw [if_pos hy, if_pos ⟨hzy, hy⟩, norm_ofReal_mul_sq]
          have := norm_add_sq_le' (a (addPair h u z)) (a (addPair h u y))
          have hp : 0 ≤ (ka N r * ka N r * (ka N r * ka N r)) ^ 2 := by positivity
          calc (ka N r * ka N r * (ka N r * ka N r)) ^ 2 * ‖a (addPair h u z) + a (addPair h u y)‖ ^ 2
              ≤ (ka N r * ka N r * (ka N r * ka N r)) ^ 2 *
                  (2 * (‖a (addPair h u z)‖ ^ 2 + ‖a (addPair h u y)‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left this hp
            _ = _ := by ring
        · rw [if_neg hy, if_neg (fun c => hy c.2)]; simp
  · rw [if_neg hu, Bdom_coeff, if_neg]
    · simp
    · rintro ⟨_, hc⟩
      by_cases hux : u = x
      · subst hux; exact hu hx
      · rw [addPair_apply_ne h x z hx hz u hux] at hc; exact hu hc

lemma ite_erase_iff (h : PartialPerm N) (z y : Fin N) (X : ℝ) :
    (if z ≠ y ∧ h.symm y = none then X else 0) = if y ∈ (freeIm h).erase z then X else 0 := by
  by_cases hc : z ≠ y ∧ h.symm y = none
  · rw [if_pos hc, if_pos (Finset.mem_erase.mpr ⟨Ne.symm hc.1, (mem_freeIm_iff h y).mpr hc.2⟩)]
  · rw [if_neg hc, if_neg]
    intro hm; rw [Finset.mem_erase] at hm
    exact hc ⟨Ne.symm hm.1, (mem_freeIm_iff h y).mp hm.2⟩

lemma comp1_sumz (r : ℕ) (hr : r < N) (y : Fin N) (h : PartialPerm N) (u : Fin N)
    (hh : size h + 1 = r) (A : Fin N → ℝ) (hA : ∀ b, 0 ≤ A b) :
    ∑ z ∈ freeIm h, ((if z = y then (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 * A z else 0) +
        (if z ≠ y ∧ h.symm y = none then 2 * (ka N r * ka N r) ^ 4 * (A z + A y) else 0)) ≤
      (if h.symm y = none then ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 +
          2 * (ka N r * ka N r) ^ 3) * A y else 0) +
        2 * (ka N r * ka N r) ^ 4 * ∑ z ∈ freeIm h, A z := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  set t := ka N r * ka N r
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  by_cases hy : h.symm y = none
  · have hym : y ∈ freeIm h := (mem_freeIm_iff h y).mpr hy
    rw [if_pos hym, if_pos hy]
    have e : ∀ z ∈ freeIm h, (if z ≠ y ∧ h.symm y = none then 2 * t ^ 4 * (A z + A y) else 0) =
        (if z ≠ y then 2 * t ^ 4 * A z else 0) + (if z ≠ y then 2 * t ^ 4 * A y else 0) := by
      intro z _
      by_cases hzy : z = y
      · simp [hzy]
      · rw [if_pos ⟨hzy, hy⟩, if_pos hzy, if_pos hzy]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
    have h1 : ∑ z ∈ freeIm h, (if z ≠ y then 2 * t ^ 4 * A z else 0) ≤
        2 * t ^ 4 * ∑ z ∈ freeIm h, A z := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro z _
      split_ifs
      · exact le_refl _
      · have := hA z; positivity
    have h2 : ∑ z ∈ freeIm h, (if z ≠ y then 2 * t ^ 4 * A y else 0) = 2 * t ^ 3 * A y := by
      rw [← Finset.sum_filter, Finset.filter_ne', Finset.sum_const, nsmul_eq_mul,
        card_freeIm_erase_real h y hym r hh]
      have : ((N : ℝ) - r) * t ^ 4 = t ^ 3 := by
        rw [show t ^ 4 = t * t ^ 3 by ring, ← mul_assoc, tm, one_mul]
      linear_combination 2 * A y * this
    linarith
  · rw [if_neg (fun hm => hy ((mem_freeIm_iff h y).mp hm)), if_neg hy, zero_add, zero_add]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro z _
    rw [if_neg (fun c => hy c.2)]
    have := hA z; positivity

lemma comp1_sumyz (r : ℕ) (hr : r < N) (h : PartialPerm N) (u : Fin N)
    (hh : size h + 1 = r) (A : Fin N → ℝ) (hA : ∀ b, 0 ≤ A b) :
    ∑ y, ∑ z ∈ freeIm h,
      ((if z = y then (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 * A z else 0) +
        (if z ≠ y ∧ h.symm y = none then 2 * (ka N r * ka N r) ^ 4 * (A z + A y) else 0)) ≤
      ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 4 * (ka N r * ka N r) ^ 3) *
        ∑ z ∈ freeIm h, A z := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  set t := ka N r * ka N r
  rw [Finset.sum_comm]
  have e : ∀ z ∈ freeIm h, ∑ y, ((if z = y then t ^ 2 * (1 - t) ^ 2 * A z else 0) +
        (if z ≠ y ∧ h.symm y = none then 2 * t ^ 4 * (A z + A y) else 0)) =
      t ^ 2 * (1 - t) ^ 2 * A z + 2 * t ^ 3 * A z +
        2 * t ^ 4 * ∑ y ∈ (freeIm h).erase z, A y := by
    intro z hz
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    simp only [ite_erase_iff h z]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
    have e3 : ∑ i ∈ (freeIm h).erase z, 2 * t ^ 4 * (A z + A i) =
        (((freeIm h).erase z).card : ℝ) * (2 * t ^ 4 * A z) +
          2 * t ^ 4 * ∑ i ∈ (freeIm h).erase z, A i := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [e3, card_freeIm_erase_real h z hz r hh]
    have : ((N : ℝ) - r) * (2 * t ^ 4 * A z) = 2 * t ^ 3 * A z := by
      rw [show 2 * t ^ 4 * A z = t * (2 * t ^ 3 * A z) by ring, ← mul_assoc, tm, one_mul]
    rw [this]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have hswap : ∑ z ∈ freeIm h, ∑ y ∈ (freeIm h).erase z, A y =
      ((N : ℝ) - r) * ∑ z ∈ freeIm h, A z := by
    rw [sum_erase_swap (freeIm h) (fun _ y => A y), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b hb
    rw [Finset.sum_const, nsmul_eq_mul, card_freeIm_erase_real h b hb r hh]
  rw [hswap]
  have : 2 * t ^ 4 * (((N : ℝ) - r) * ∑ z ∈ freeIm h, A z) = 2 * t ^ 3 * ∑ z ∈ freeIm h, A z := by
    rw [show 2 * t ^ 4 * (((N : ℝ) - r) * ∑ z ∈ freeIm h, A z) =
      2 * t ^ 3 * (((N : ℝ) - r) * t) * ∑ z ∈ freeIm h, A z by ring, tm, mul_one]
  rw [this]
  apply le_of_eq; ring

lemma sum_ndom_le (x0 : Fin N) {F : PartialPerm N → Fin N → ℝ} (hF : ∀ h u, 0 ≤ F h u) :
    ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x0), ∑ u,
      (if NotInDom h u then F h u else 0) ≤
    ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u), F h u := by
  calc _ ≤ ∑ h, ∑ u, (if NotInDom h u then F h u else 0) := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro h; apply Finset.sum_nonneg; intro u _; split_ifs
        · exact hF h u
        · exact le_refl _
    _ = ∑ u, ∑ h, (if NotInDom h u then F h u else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_filter]

lemma comp1_h (r : ℕ) (hr : r < N) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (hx : h x = none) :
    ∑ z ∈ freeIm h, ∑ u, ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 ≤
      ∑ u, (if NotInDom h u then
        (if h.symm y = none then ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 +
          2 * (ka N r * ka N r) ^ 3) * ‖a (addPair h u y)‖ ^ 2 else 0) +
        2 * (ka N r * ka N r) ^ 4 * ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 else 0) := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  have hRnn : ∀ u, 0 ≤ (if NotInDom h u then
        (if h.symm y = none then ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 +
          2 * (ka N r * ka N r) ^ 3) * ‖a (addPair h u y)‖ ^ 2 else 0) +
        2 * (ka N r * ka N r) ^ 4 * ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 else 0) := by
    intro u
    split_ifs <;> positivity
  by_cases hh : size h + 1 = r
  · rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro u _
    calc ∑ z ∈ freeIm h, ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2
        ≤ ∑ z ∈ freeIm h, (if h u = none then
          (if z = y then (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 *
              ‖a (addPair h u z)‖ ^ 2 else 0) +
          (if z ≠ y ∧ h.symm y = none then 2 * (ka N r * ka N r) ^ 4 *
              (‖a (addPair h u z)‖ ^ 2 + ‖a (addPair h u y)‖ ^ 2) else 0)
          else 0) := by
          apply Finset.sum_le_sum; intro z hz
          exact comp1_pb r hr x y a ha h z u hx ((mem_freeIm_iff h z).mp hz) hh
      _ ≤ _ := by
          by_cases hu : h u = none
          · have hu' : NotInDom h u := hu
            simp only [if_pos hu, if_pos hu']
            exact comp1_sumz r hr y h u hh (fun b => ‖a (addPair h u b)‖ ^ 2)
              (fun b => by positivity)
          · have hu' : ¬ NotInDom h u := hu
            simp only [if_neg hu, if_neg hu', Finset.sum_const_zero, le_refl]
  · have e : ∀ z ∈ freeIm h, ∀ u,
        ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 = 0 := by
      intro z hz u
      rw [Bdom_coeff, if_neg]
      · simp
      · rintro ⟨hs, _⟩
        rw [size_addPair h x z hx ((mem_freeIm_iff h z).mp hz)] at hs
        exact hh hs
    rw [Finset.sum_congr rfl (fun z hz => Finset.sum_congr rfl (fun u _ => e z hz u))]
    simp only [Finset.sum_const_zero]
    exact Finset.sum_nonneg (fun u _ => hRnn u)

lemma comp1_out_zero (r : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x), ∑ u,
      ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (g, u)‖ ^ 2 = 0 := by
  apply Finset.sum_eq_zero; intro g hg; apply Finset.sum_eq_zero; intro u _
  rw [comp1_out r x y a ha g u ((mem_ndom_iff g x).mp hg)]; simp

lemma count_one' (y : Fin N) (a : Hil (PartialPerm N)) (c : ℝ) (hc : 0 ≤ c) :
    ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
      (if h.symm y = none then c * ‖a (addPair h u y)‖ ^ 2 else 0) ≤ c * ‖a‖ ^ 2 := by
  have e : ∀ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
      (if h.symm y = none then c * ‖a (addPair h u y)‖ ^ 2 else 0) =
      c * ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
      (if h.symm y = none then ‖a (addPair h u y)‖ ^ 2 else 0) := by
    intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _; split_ifs <;> simp
  simp only [e]
  rw [← Finset.mul_sum, norm_sq_eq_sum']
  apply mul_le_mul_of_nonneg_left _ hc
  exact count_one y (fun g => ‖a g‖ ^ 2) (fun g => by positivity)

lemma comp1_row (r : ℕ) (hr : r < N) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ‖Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))‖ ^ 2 ≤
      ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 2 * (ka N r * ka N r) ^ 3 +
        2 * (ka N r * ka N r) ^ 4 * r) * ‖a‖ ^ 2 := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  rw [norm_sq_pair, sum_split_x x (fun g => ∑ u, ‖_‖ ^ 2), comp1_out_zero r x y a ha, zero_add]
  calc _ ≤ ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), ∑ u,
        (if NotInDom h u then
        (if h.symm y = none then ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 +
          2 * (ka N r * ka N r) ^ 3) * ‖a (addPair h u y)‖ ^ 2 else 0) +
        2 * (ka N r * ka N r) ^ 4 * ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 else 0) := by
        apply Finset.sum_le_sum; intro h hh
        exact comp1_h r hr x y a ha h ((mem_ndom_iff h x).mp hh)
    _ ≤ ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
        ((if h.symm y = none then ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 +
          2 * (ka N r * ka N r) ^ 3) * ‖a (addPair h u y)‖ ^ 2 else 0) +
        2 * (ka N r * ka N r) ^ 4 * ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2) := by
        apply sum_ndom_le x
        intro h u
        apply add_nonneg
        · split_ifs <;> positivity
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
    _ = ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
        (if h.symm y = none then ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 +
          2 * (ka N r * ka N r) ^ 3) * ‖a (addPair h u y)‖ ^ 2 else 0) +
        2 * (ka N r * ka N r) ^ 4 * ∑ u, ∑ h ∈ Finset.univ.filter
          (fun h : PartialPerm N => NotInDom h u), ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 2 * (ka N r * ka N r) ^ 3) *
          ‖a‖ ^ 2 + 2 * (ka N r * ka N r) ^ 4 * (r * ‖a‖ ^ 2) := by
        rw [count_size (fun g => ‖a g‖ ^ 2), Kr_size_sum r a ha]
        have := count_one' y a ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 +
          2 * (ka N r * ka N r) ^ 3) (by positivity)
        linarith
    _ = _ := by ring

lemma comp1_h2 (r : ℕ) (hr : r < N) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (h : PartialPerm N) (hx : h x = none) :
    ∑ y, ∑ z ∈ freeIm h, ∑ u,
      ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 ≤
      ∑ u, (if NotInDom h u then
        ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 4 * (ka N r * ka N r) ^ 3) *
          ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 else 0) := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  by_cases hh : size h + 1 = r
  · calc _ ≤ ∑ y, ∑ z ∈ freeIm h, ∑ u, (if h u = none then
          (if z = y then (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 *
              ‖a (addPair h u z)‖ ^ 2 else 0) +
          (if z ≠ y ∧ h.symm y = none then 2 * (ka N r * ka N r) ^ 4 *
              (‖a (addPair h u z)‖ ^ 2 + ‖a (addPair h u y)‖ ^ 2) else 0)
          else 0) := by
          apply Finset.sum_le_sum; intro y _; apply Finset.sum_le_sum; intro z hz
          apply Finset.sum_le_sum; intro u _
          exact comp1_pb r hr x y a ha h z u hx ((mem_freeIm_iff h z).mp hz) hh
      _ = ∑ u, ∑ y, ∑ z ∈ freeIm h, (if h u = none then
          (if z = y then (ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 *
              ‖a (addPair h u z)‖ ^ 2 else 0) +
          (if z ≠ y ∧ h.symm y = none then 2 * (ka N r * ka N r) ^ 4 *
              (‖a (addPair h u z)‖ ^ 2 + ‖a (addPair h u y)‖ ^ 2) else 0)
          else 0) := by
          conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ ≤ _ := by
          apply Finset.sum_le_sum; intro u _
          by_cases hu : h u = none
          · have hu' : NotInDom h u := hu
            simp only [if_pos hu, if_pos hu']
            exact comp1_sumyz r hr h u hh (fun b => ‖a (addPair h u b)‖ ^ 2)
              (fun b => by positivity)
          · have hu' : ¬ NotInDom h u := hu
            simp only [if_neg hu, if_neg hu', Finset.sum_const_zero, le_refl]
  · have e : ∀ y, ∀ z ∈ freeIm h, ∀ u,
        ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 = 0 := by
      intro y z hz u
      rw [Bdom_coeff, if_neg]
      · simp
      · rintro ⟨hs, _⟩
        rw [size_addPair h x z hx ((mem_freeIm_iff h z).mp hz)] at hs
        exact hh hs
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl
      (fun z hz => Finset.sum_congr rfl (fun u _ => e y z hz u)))]
    simp only [Finset.sum_const_zero]
    apply Finset.sum_nonneg; intro u _
    split_ifs
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
    · exact le_refl _

lemma comp1_col (r : ℕ) (hr : r < N) (x : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ∑ y, ‖Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))‖ ^ 2 ≤
      ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 4 * (ka N r * ka N r) ^ 3) * r *
        ‖a‖ ^ 2 := by
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hr
  have e : ∀ y, ‖Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))‖ ^ 2 =
      ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), ∑ z ∈ freeIm h, ∑ u,
        ‖(Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 := by
    intro y
    rw [norm_sq_pair, sum_split_x x (fun g => ∑ u, ‖_‖ ^ 2), comp1_out_zero r x y a ha, zero_add]
  simp only [e]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), ∑ u,
        (if NotInDom h u then
        ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 4 * (ka N r * ka N r) ^ 3) *
          ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 else 0) := by
        apply Finset.sum_le_sum; intro h hh
        exact comp1_h2 r hr x a ha h ((mem_ndom_iff h x).mp hh)
    _ ≤ ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
        ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 4 * (ka N r * ka N r) ^ 3) *
          ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 := by
        apply sum_ndom_le x
        intro h u
        exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))
    _ = ((ka N r * ka N r) ^ 2 * (1 - ka N r * ka N r) ^ 2 + 4 * (ka N r * ka N r) ^ 3) *
          ∑ u, ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h u),
          ∑ z ∈ freeIm h, ‖a (addPair h u z)‖ ^ 2 := by
        simp only [Finset.mul_sum]
    _ = _ := by
        rw [count_size (fun g => ‖a g‖ ^ 2), Kr_size_sum r a ha]; ring

/-! ### Component 3 bound -/

lemma comp3_partA (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1)) :
    ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x), ∑ u,
      ‖(Bdom N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, u)‖ ^ 2 ≤
      (ka N q * (ka N (q + 1) * ka N (q + 1))) ^ 2 * ‖a‖ ^ 2 := by
  set c := (ka N q * (ka N (q + 1) * ka N (q + 1))) ^ 2
  have hc : 0 ≤ c := by positivity
  calc _ ≤ ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x), ∑ u,
        (if NotInDom g u then (if g.symm y = none then c * ‖a (addPair g u y)‖ ^ 2 else 0)
          else 0) := by
        apply Finset.sum_le_sum; intro g hg; apply Finset.sum_le_sum; intro u _
        have hgx := (mem_ndom_iff g x).mp hg
        by_cases hu : NotInDom g u
        · rw [if_pos hu]
          by_cases hgs : size g = q
          · rw [comp3_out q x y a ha g u hgs hgx hu]
            by_cases hux : u = x
            · rw [if_pos hux]; simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero,
                not_false_eq_true, zero_pow]; split_ifs <;> positivity
            · rw [if_neg hux]
              by_cases hy : g.symm y = none
              · rw [if_pos hy, if_pos hy, norm_ofReal_mul_sq]; apply le_of_eq; ring
              · rw [if_neg hy, if_neg hy]; simp
          · rw [Bdom_coeff, if_neg (fun c => hgs c.1)]; simp only [norm_zero, ne_eq,
              OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; split_ifs <;> positivity
        · rw [if_neg hu, Bdom_coeff, if_neg (fun c => hu c.2)]; simp
    _ ≤ ∑ u, ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g u),
          (if g.symm y = none then c * ‖a (addPair g u y)‖ ^ 2 else 0) := by
        apply sum_ndom_le x; intro g u; split_ifs <;> positivity
    _ ≤ c * ‖a‖ ^ 2 := count_one' y a c hc

lemma comp3_partB_h (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (h : PartialPerm N) (hx : h x = none) :
    ∑ z ∈ freeIm h, ∑ u,
      ‖(Bdom N (q + 1) (Lproj N (q + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 ≤
      if h.symm y = none then (ka N q * (ka N q * ka N q)) ^ 2 *
        ∑ u, (if NotInDom (addPair h x y) u then
          ∑ z ∈ freeIm (addPair h x y), ‖a (addPair (addPair h x y) u z)‖ ^ 2 else 0)
      else 0 := by
  set c := (ka N q * (ka N q * ka N q)) ^ 2
  have hc : 0 ≤ c := by positivity
  by_cases hhq : size h + 1 = q
  · by_cases hy : h.symm y = none
    · rw [if_pos hy, Finset.mul_sum, Finset.sum_comm]
      apply le_of_eq
      apply Finset.sum_congr rfl; intro u _
      by_cases hu : h u = none ∧ u ≠ x
      · have hu' : NotInDom (addPair h x y) u := by
          show (addPair h x y) u = none
          rw [addPair_apply_ne h x y hx hy u hu.2, hu.1]
        rw [if_pos hu', freeIm_addPair h x y hx hy, Finset.mul_sum,
          ← Finset.add_sum_erase _ _ ((mem_freeIm_iff h y).mpr hy)]
        rw [comp3_in q x y a ha h y u hx hy hhq hu.1 hu.2, if_pos rfl]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
        apply Finset.sum_congr rfl; intro z hz
        rw [Finset.mem_erase] at hz
        rw [comp3_in q x y a ha h z u hx ((mem_freeIm_iff h z).mp hz.2) hhq hu.1 hu.2,
          if_neg hz.1, if_pos hy, norm_ofReal_mul_sq]
      · have hu' : ¬ NotInDom (addPair h x y) u := by
          intro hc'
          have hc2 : (addPair h x y) u = none := hc'
          by_cases hux : u = x
          · subst hux; rw [addPair_apply_self h u y hx hy] at hc2; exact absurd hc2 (by simp)
          · rw [addPair_apply_ne h x y hx hy u hux] at hc2; exact hu ⟨hc2, hux⟩
        rw [if_neg hu', mul_zero]
        apply Finset.sum_eq_zero; intro z hz
        rw [Bdom_coeff, if_neg]
        · simp
        · rintro ⟨_, hc2⟩
          by_cases hux : u = x
          · subst hux; rw [addPair_apply_self h u z hx ((mem_freeIm_iff h z).mp hz)] at hc2
            exact absurd hc2 (by simp)
          · rw [addPair_apply_ne h x z hx ((mem_freeIm_iff h z).mp hz) u hux] at hc2
            exact hu ⟨hc2, hux⟩
    · rw [if_neg hy]
      apply le_of_eq
      apply Finset.sum_eq_zero; intro z hz; apply Finset.sum_eq_zero; intro u _
      have hz' := (mem_freeIm_iff h z).mp hz
      by_cases hu : h u = none ∧ u ≠ x
      · rw [comp3_in q x y a ha h z u hx hz' hhq hu.1 hu.2]
        split_ifs <;> simp
      · rw [Bdom_coeff, if_neg]
        · simp
        · rintro ⟨_, hc2⟩
          by_cases hux : u = x
          · subst hux; rw [addPair_apply_self h u z hx hz'] at hc2; exact absurd hc2 (by simp)
          · rw [addPair_apply_ne h x z hx hz' u hux] at hc2; exact hu ⟨hc2, hux⟩
  · have e : ∀ z ∈ freeIm h, ∀ u,
        ‖(Bdom N (q + 1) (Lproj N (q + 1) (compM x y a))) (addPair h x z, u)‖ ^ 2 = 0 := by
      intro z hz u
      rw [Bdom_coeff, if_neg]
      · simp
      · rintro ⟨hs, _⟩
        rw [size_addPair h x z hx ((mem_freeIm_iff h z).mp hz)] at hs
        exact hhq hs
    rw [Finset.sum_congr rfl (fun z hz => Finset.sum_congr rfl (fun u _ => e z hz u))]
    simp only [Finset.sum_const_zero]
    split_ifs
    · apply mul_nonneg hc; apply Finset.sum_nonneg; intro u _; split_ifs
      · exact Finset.sum_nonneg (fun _ _ => by positivity)
      · exact le_refl _
    · exact le_refl _

lemma G_total (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    ∑ f : PartialPerm N, ∑ u, (if NotInDom f u then
      ∑ z ∈ freeIm f, ‖a (addPair f u z)‖ ^ 2 else 0) = r * ‖a‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp only [← Finset.sum_filter]
  rw [count_size (fun g => ‖a g‖ ^ 2), Kr_size_sum r a ha]

lemma comp3_bound (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1)) :
    ‖Bdom N (q + 1) (Lproj N (q + 1) (compM x y a))‖ ^ 2 ≤
      ((ka N q * (ka N (q + 1) * ka N (q + 1))) ^ 2 +
        (ka N q * (ka N q * ka N q)) ^ 2 * (q + 1)) * ‖a‖ ^ 2 := by
  set c := (ka N q * (ka N q * ka N q)) ^ 2
  have hc : 0 ≤ c := by positivity
  rw [norm_sq_pair, sum_split_x x (fun g => ∑ u, ‖_‖ ^ 2), add_mul]
  apply add_le_add (comp3_partA q x y a ha)
  have hG : ∀ f : PartialPerm N, 0 ≤ ∑ u, (if NotInDom f u then
      ∑ z ∈ freeIm f, ‖a (addPair f u z)‖ ^ 2 else 0) := by
    intro f; apply Finset.sum_nonneg; intro u _; split_ifs
    · exact Finset.sum_nonneg (fun _ _ => by positivity)
    · exact le_refl _
  calc _ ≤ ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
        (if h.symm y = none then c * ∑ u, (if NotInDom (addPair h x y) u then
          ∑ z ∈ freeIm (addPair h x y), ‖a (addPair (addPair h x y) u z)‖ ^ 2 else 0) else 0) := by
        apply Finset.sum_le_sum; intro h hh
        exact comp3_partB_h q x y a ha h ((mem_ndom_iff h x).mp hh)
    _ = ∑ g, if g x = some y then c * ∑ u, (if NotInDom g u then
          ∑ z ∈ freeIm g, ‖a (addPair g u z)‖ ^ 2 else 0) else 0 :=
        count_fiber x y (fun g => c * ∑ u, (if NotInDom g u then
          ∑ z ∈ freeIm g, ‖a (addPair g u z)‖ ^ 2 else 0))
    _ ≤ ∑ g : PartialPerm N, c * ∑ u, (if NotInDom g u then
          ∑ z ∈ freeIm g, ‖a (addPair g u z)‖ ^ 2 else 0) := by
        apply Finset.sum_le_sum; intro g _
        split_ifs
        · exact le_refl _
        · exact mul_nonneg hc (hG g)
    _ = c * ((q + 1 : ℕ) * ‖a‖ ^ 2) := by rw [← Finset.mul_sum, G_total (q + 1) a ha]
    _ = _ := by push_cast; ring

/-! ### Component 2 bounds -/

lemma comp2_zero_in (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (h : PartialPerm N) (z b : Fin N) (hx : h x = none) (hz : h.symm z = none) :
    (Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (addPair h x z, b) = 0 := by
  by_cases hc : size (addPair h x z) = q ∧ (addPair h x z).symm b = none
  · have hs := hc.1
    rw [size_addPair h x z hx hz] at hs
    have hb := (addPair_symm_none_iff h x z b hx hz).mp hc.2
    exact comp2_in q x y a ha h z b hx hz hs hb.2 hb.1
  · rw [Bim_coeff, if_neg hc]

lemma comp2_out_full (q : ℕ) (x y : Fin N) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N (q + 1))
    (g : PartialPerm N) (b : Fin N) (hgx : g x = none) :
    (Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, b) =
      if size g = q ∧ g.symm b = none then
      ((ka N q : ℝ) : ℂ) * (((((if b = y then 1 else 0) -
          (if g.symm y = none then ka N q * ka N q else 0)) : ℝ) : ℂ) * a (addPair g x y) -
        (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
          a (addPair g x b)) else 0 := by
  by_cases hc : size g = q ∧ g.symm b = none
  · rw [if_pos hc, comp2_out q x y a ha g b hc.1 hgx hc.2]
  · rw [if_neg hc, Bim_coeff, if_neg hc]

lemma norm_sub_sq_le2 (p q : ℂ) : ‖p - q‖ ^ 2 ≤ 2 * (‖p‖ ^ 2 + ‖q‖ ^ 2) := by
  have := norm_sub_le p q
  have h0 : 0 ≤ ‖p - q‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), norm_nonneg p, norm_nonneg q]

lemma norm_sub_sub_sq_le3 (p q s : ℂ) : ‖p - q - s‖ ^ 2 ≤ 3 * (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖s‖ ^ 2) := by
  have h1 : ‖p - q - s‖ ≤ ‖p‖ + ‖q‖ + ‖s‖ := by
    calc ‖p - q - s‖ ≤ ‖p - q‖ + ‖s‖ := norm_sub_le _ _
      _ ≤ ‖p‖ + ‖q‖ + ‖s‖ := by linarith [norm_sub_le p q]
  have h0 : 0 ≤ ‖p - q - s‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖q‖ - ‖s‖), sq_nonneg (‖p‖ - ‖s‖),
    norm_nonneg p, norm_nonneg q, norm_nonneg s]

lemma norm_sum_sq_le_card {ι : Type*} (S : Finset ι) (w : ι → ℂ) :
    ‖∑ i ∈ S, w i‖ ^ 2 ≤ S.card * ∑ i ∈ S, ‖w i‖ ^ 2 := by
  have h1 := norm_sum_le S w
  have h2 := sq_sum_le_card_mul_sum_sq (s := S) (f := fun i => ‖w i‖)
  have h0 : 0 ≤ ‖∑ i ∈ S, w i‖ := norm_nonneg _
  calc ‖∑ i ∈ S, w i‖ ^ 2 ≤ (∑ i ∈ S, ‖w i‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

lemma t_facts_q (q : ℕ) (hq : q + 1 < N) :
    ((N : ℝ) - q) * (ka N q * ka N q) = 1 ∧ ((N : ℝ) - (q + 1 : ℕ)) * (ka N (q + 1) * ka N (q + 1)) = 1
      ∧ 0 ≤ ka N q * ka N q ∧ ka N q * ka N q ≤ 1 := by
  obtain ⟨a0, a1, a2⟩ := t_facts (N := N) q (by omega)
  obtain ⟨b0, b1, b2⟩ := t_facts (N := N) (q + 1) hq
  exact ⟨a2, b2, a0, a1⟩

lemma comp2_col_g (q : ℕ) (hq : q + 1 < N) (x : Fin N) (a : Hil (PartialPerm N))
    (ha : a ∈ Kr N (q + 1)) (g : PartialPerm N) (hgx : g x = none) :
    ∑ y, ∑ b, ‖(Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, b)‖ ^ 2 ≤
      2 * (ka N q * ka N q) * (1 - ka N q * ka N q + ka N (q + 1) * ka N (q + 1)) *
        ∑ b ∈ freeIm g, ‖a (addPair g x b)‖ ^ 2 := by
  obtain ⟨tq, tr, t0, t1⟩ := t_facts_q (N := N) q hq
  set s := ka N q * ka N q
  set t := ka N (q + 1) * ka N (q + 1)
  have ht0 : 0 ≤ t := mul_self_nonneg _
  by_cases hgs : size g = q
  · have e : ∀ y b, ‖(Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, b)‖ ^ 2 ≤
        if b ∈ freeIm g then 2 * s * (((if b = y then 1 else 0) -
          (if g.symm y = none then s else 0)) ^ 2 * ‖a (addPair g x y)‖ ^ 2 +
          (if g.symm y = none ∧ y ≠ b then t else 0) ^ 2 * ‖a (addPair g x b)‖ ^ 2) else 0 := by
      intro y b
      rw [comp2_out_full q x y a ha g b hgx]
      by_cases hb : g.symm b = none
      · rw [if_pos ⟨hgs, hb⟩, if_pos ((mem_freeIm_iff g b).mpr hb), norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
        have := norm_sub_sq_le2 ((((((if b = y then 1 else 0) -
          (if g.symm y = none then s else 0)) : ℝ) : ℂ)) * a (addPair g x y))
          ((((if g.symm y = none ∧ y ≠ b then t else 0) : ℝ) : ℂ) * a (addPair g x b))
        rw [norm_ofReal_mul_sq, norm_ofReal_mul_sq] at this
        have hs' : (ka N q) ^ 2 = s := by rw [sq]
        rw [hs']
        calc s * ‖_‖ ^ 2 ≤ s * (2 * ((((if b = y then 1 else 0) -
              (if g.symm y = none then s else 0))) ^ 2 * ‖a (addPair g x y)‖ ^ 2 +
              (if g.symm y = none ∧ y ≠ b then t else 0) ^ 2 * ‖a (addPair g x b)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left this t0
          _ = _ := by ring
      · rw [if_neg (fun c => hb c.2), if_neg (fun hm => hb ((mem_freeIm_iff g b).mp hm))]; simp
    calc _ ≤ ∑ y, ∑ b, (if b ∈ freeIm g then 2 * s * (((if b = y then 1 else 0) -
          (if g.symm y = none then s else 0)) ^ 2 * ‖a (addPair g x y)‖ ^ 2 +
          (if g.symm y = none ∧ y ≠ b then t else 0) ^ 2 * ‖a (addPair g x b)‖ ^ 2) else 0) := by
          apply Finset.sum_le_sum; intro y _; apply Finset.sum_le_sum; intro b _; exact e y b
      _ = 2 * s * (∑ y, ‖a (addPair g x y)‖ ^ 2 * ∑ b ∈ freeIm g, ((if b = y then 1 else 0) -
          (if g.symm y = none then s else 0)) ^ 2) +
          2 * s * (∑ b ∈ freeIm g, ‖a (addPair g x b)‖ ^ 2 *
            ∑ y, (if g.symm y = none ∧ y ≠ b then t else 0) ^ 2) := by
          simp only [Finset.sum_ite_mem, Finset.univ_inter, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _; ring
          · rw [Finset.sum_comm, Finset.mul_sum]; apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      _ = 2 * s * ((1 - s) * ∑ y ∈ freeIm g, ‖a (addPair g x y)‖ ^ 2) +
          2 * s * (t * ∑ b ∈ freeIm g, ‖a (addPair g x b)‖ ^ 2) := by
          congr 2
          · rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun y => g.symm y = none)]
            have e1 : ∀ y ∈ Finset.univ.filter (fun y => g.symm y = none),
                ‖a (addPair g x y)‖ ^ 2 * ∑ b ∈ freeIm g, ((if b = y then 1 else 0) -
                  (if g.symm y = none then s else 0)) ^ 2 = (1 - s) * ‖a (addPair g x y)‖ ^ 2 := by
              intro y hy
              have hy' := (Finset.mem_filter.mp hy).2
              rw [sum_sq_delta, if_pos ((mem_freeIm_iff g y).mpr hy'), if_pos hy',
                card_freeIm_real g q hgs]
              have : ((N : ℝ) - q) * s ^ 2 = s := by rw [sq, ← mul_assoc, tq, one_mul]
              rw [show (1 - 2 * s + ((N : ℝ) - q) * s ^ 2) = 1 - s by linarith]; ring
            have e2 : ∀ y ∈ Finset.univ.filter (fun y => ¬ g.symm y = none),
                ‖a (addPair g x y)‖ ^ 2 * ∑ b ∈ freeIm g, ((if b = y then 1 else 0) -
                  (if g.symm y = none then s else 0)) ^ 2 = 0 := by
              intro y hy
              have hy' := (Finset.mem_filter.mp hy).2
              rw [sum_sq_delta, if_neg (fun hm => hy' ((mem_freeIm_iff g y).mp hm)), if_neg hy']
              ring
            rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, Finset.sum_const_zero, add_zero]
            apply Finset.sum_congr _ (fun _ _ => rfl)
            ext y; rw [Finset.mem_filter, mem_freeIm_iff]; simp
          · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro b hb
            have e3 : ∀ y, (if g.symm y = none ∧ y ≠ b then t else 0) ^ 2 =
                if y ∈ (freeIm g).erase b then t ^ 2 else 0 := by
              intro y
              by_cases hc : g.symm y = none ∧ y ≠ b
              · rw [if_pos hc, if_pos (Finset.mem_erase.mpr ⟨hc.2, (mem_freeIm_iff g y).mpr hc.1⟩)]
              · rw [if_neg hc, if_neg]
                · ring
                · intro hm; rw [Finset.mem_erase] at hm
                  exact hc ⟨(mem_freeIm_iff g y).mp hm.2, hm.1⟩
            simp only [e3]
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
              card_freeIm_erase_real g b hb (q + 1) (by omega)]
            have : ((N : ℝ) - (q + 1 : ℕ)) * t ^ 2 = t := by rw [sq, ← mul_assoc, tr, one_mul]
            rw [this]; ring
      _ = _ := by ring
  · have e : ∀ y b, ‖(Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, b)‖ ^ 2 = 0 := by
      intro y b; rw [Bim_coeff, if_neg (fun c => hgs c.1)]; simp
    simp only [e, Finset.sum_const_zero]
    have : 0 ≤ 1 - s + t := by linarith
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))

lemma comp2_in_zero_sum (q : ℕ) (x : Fin N) (y : Fin N) (a : Hil (PartialPerm N))
    (ha : a ∈ Kr N (q + 1)) :
    ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), ∑ z ∈ freeIm h, ∑ b,
      ‖(Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (addPair h x z, b)‖ ^ 2 = 0 := by
  apply Finset.sum_eq_zero; intro h hh; apply Finset.sum_eq_zero; intro z hz
  apply Finset.sum_eq_zero; intro b _
  rw [comp2_zero_in q x y a ha h z b ((mem_ndom_iff h x).mp hh) ((mem_freeIm_iff h z).mp hz)]
  simp

lemma split_le_norm (x : Fin N) (a : Hil (PartialPerm N)) :
    ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x),
      ∑ b ∈ freeIm g, ‖a (addPair g x b)‖ ^ 2 ≤ ‖a‖ ^ 2 := by
  rw [norm_sq_split x a]
  have : 0 ≤ ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x), ‖a g‖ ^ 2 :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  linarith

lemma comp2_col (q : ℕ) (hq : q + 1 < N) (x : Fin N) (a : Hil (PartialPerm N))
    (ha : a ∈ Kr N (q + 1)) :
    ∑ y, ‖Bim N (q + 1) (Lproj N (q + 1) (compM x y a))‖ ^ 2 ≤
      2 * (ka N q * ka N q) * (1 - ka N q * ka N q + ka N (q + 1) * ka N (q + 1)) * ‖a‖ ^ 2 := by
  obtain ⟨tq, tr, t0, t1⟩ := t_facts_q (N := N) q hq
  have hC : 0 ≤ 2 * (ka N q * ka N q) * (1 - ka N q * ka N q + ka N (q + 1) * ka N (q + 1)) := by
    have : 0 ≤ ka N (q + 1) * ka N (q + 1) := mul_self_nonneg _
    have : 0 ≤ 1 - ka N q * ka N q + ka N (q + 1) * ka N (q + 1) := by linarith
    positivity
  have e : ∀ y, ‖Bim N (q + 1) (Lproj N (q + 1) (compM x y a))‖ ^ 2 =
      ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x), ∑ b,
        ‖(Bim N (q + 1) (Lproj N (q + 1) (compM x y a))) (g, b)‖ ^ 2 := by
    intro y
    rw [norm_sq_pair, sum_split_x x (fun g => ∑ b, ‖_‖ ^ 2), comp2_in_zero_sum q x y a ha, add_zero]
  simp only [e]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x),
        2 * (ka N q * ka N q) * (1 - ka N q * ka N q + ka N (q + 1) * ka N (q + 1)) *
          ∑ b ∈ freeIm g, ‖a (addPair g x b)‖ ^ 2 := by
        apply Finset.sum_le_sum; intro g hg
        exact comp2_col_g q hq x a ha g ((mem_ndom_iff g x).mp hg)
    _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (split_le_norm x a) hC

lemma filter_symm_eq_freeIm (g : PartialPerm N) :
    (Finset.univ.filter (fun y => g.symm y = none)) = freeIm g := by
  ext y; rw [Finset.mem_filter, mem_freeIm_iff]; simp

lemma comp2_sum_formula (q : ℕ) (x : Fin N) (af : Fin N → Hil (PartialPerm N))
    (haf : ∀ y, af y ∈ Kr N (q + 1)) (g : PartialPerm N) (b : Fin N) (hgx : g x = none)
    (hg : size g = q) (hb : g.symm b = none) :
    (∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) (g, b) =
      ((ka N q : ℝ) : ℂ) * (af b (addPair g x b) -
        ((ka N q * ka N q : ℝ) : ℂ) * ∑ y ∈ freeIm g, af y (addPair g x y) -
        ((ka N (q + 1) * ka N (q + 1) : ℝ) : ℂ) *
          ∑ y ∈ (freeIm g).erase b, af y (addPair g x b)) := by
  rw [sum_apply']
  simp only [comp2_out q x _ _ (haf _) g b hg hgx hb]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  congr 1
  have e1 : ∑ y, (((((if b = y then 1 else 0) - (if g.symm y = none then ka N q * ka N q else 0)) :
      ℝ) : ℂ)) * af y (addPair g x y) = af b (addPair g x b) -
        ((ka N q * ka N q : ℝ) : ℂ) * ∑ y ∈ freeIm g, af y (addPair g x y) := by
    have : ∀ y, (((((if b = y then 1 else 0) - (if g.symm y = none then ka N q * ka N q else 0)) :
        ℝ) : ℂ)) * af y (addPair g x y) = (if b = y then af y (addPair g x y) else 0) -
        (if g.symm y = none then ((ka N q * ka N q : ℝ) : ℂ) * af y (addPair g x y) else 0) := by
      intro y; split_ifs <;> push_cast <;> ring
    simp only [this]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), ← Finset.sum_filter,
      filter_symm_eq_freeIm, Finset.mul_sum]
  have e2 : ∑ y, (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
      af y (addPair g x b) = ((ka N (q + 1) * ka N (q + 1) : ℝ) : ℂ) *
        ∑ y ∈ (freeIm g).erase b, af y (addPair g x b) := by
    have : ∀ y, (((if g.symm y = none ∧ y ≠ b then ka N (q + 1) * ka N (q + 1) else 0) : ℝ) : ℂ) *
        af y (addPair g x b) = if y ∈ (freeIm g).erase b then
          ((ka N (q + 1) * ka N (q + 1) : ℝ) : ℂ) * af y (addPair g x b) else 0 := by
      intro y
      by_cases hc : g.symm y = none ∧ y ≠ b
      · rw [if_pos hc, if_pos (Finset.mem_erase.mpr ⟨hc.2, (mem_freeIm_iff g y).mpr hc.1⟩)]
      · rw [if_neg hc, if_neg]
        · simp
        · intro hm; rw [Finset.mem_erase] at hm
          exact hc ⟨(mem_freeIm_iff g y).mp hm.2, hm.1⟩
    simp only [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  rw [e1, e2]

lemma comp2_V_zero (q : ℕ) (x : Fin N) (af : Fin N → Hil (PartialPerm N)) (g : PartialPerm N)
    (b : Fin N) (hc : ¬ (size g = q ∧ g.symm b = none)) :
    (∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) (g, b) = 0 := by
  rw [sum_apply']; apply Finset.sum_eq_zero; intro y _; rw [Bim_coeff, if_neg hc]

lemma comp2_row_g (q : ℕ) (hq : q + 1 < N) (x : Fin N) (af : Fin N → Hil (PartialPerm N))
    (haf : ∀ y, af y ∈ Kr N (q + 1)) (g : PartialPerm N) (hgx : g x = none) :
    ∑ b, ‖(∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) (g, b)‖ ^ 2 ≤
      3 * (ka N q * ka N q) * (2 * ∑ b ∈ freeIm g, ‖af b (addPair g x b)‖ ^ 2 +
        ka N (q + 1) * ka N (q + 1) * ∑ y, ∑ b ∈ freeIm g, ‖af y (addPair g x b)‖ ^ 2) := by
  obtain ⟨tq, tr, t0, t1⟩ := t_facts_q (N := N) q hq
  set s := ka N q * ka N q
  set t := ka N (q + 1) * ka N (q + 1)
  have ht0 : 0 ≤ t := mul_self_nonneg _
  by_cases hgs : size g = q
  · have hz : ∀ b, b ∉ freeIm g →
        ‖(∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) (g, b)‖ ^ 2 = 0 := by
      intro b hb
      rw [comp2_V_zero q x af g b (fun c => hb ((mem_freeIm_iff g b).mpr c.2))]; simp
    rw [← Finset.sum_subset (Finset.subset_univ (freeIm g)) (fun b _ hb => hz b hb)]
    have hb_bound : ∀ b ∈ freeIm g,
        ‖(∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) (g, b)‖ ^ 2 ≤
        3 * s * (‖af b (addPair g x b)‖ ^ 2 + s * ∑ y ∈ freeIm g, ‖af y (addPair g x y)‖ ^ 2 +
          t * ∑ y, ‖af y (addPair g x b)‖ ^ 2) := by
      intro b hb
      have hb' := (mem_freeIm_iff g b).mp hb
      rw [comp2_sum_formula q x af haf g b hgx hgs hb', norm_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have h3 := norm_sub_sub_sq_le3 (af b (addPair g x b))
        (((s : ℝ) : ℂ) * ∑ y ∈ freeIm g, af y (addPair g x y))
        (((t : ℝ) : ℂ) * ∑ y ∈ (freeIm g).erase b, af y (addPair g x b))
      rw [norm_ofReal_mul_sq, norm_ofReal_mul_sq] at h3
      have hc1 := norm_sum_sq_le_card (freeIm g) (fun y => af y (addPair g x y))
      have hc2 := norm_sum_sq_le_card ((freeIm g).erase b) (fun y => af y (addPair g x b))
      rw [card_freeIm_real g q hgs] at hc1
      rw [card_freeIm_erase_real g b hb (q + 1) (by omega)] at hc2
      have hsub : ∑ y ∈ (freeIm g).erase b, ‖af y (addPair g x b)‖ ^ 2 ≤
          ∑ y, ‖af y (addPair g x b)‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => by positivity)
      have hs2 : (ka N q) ^ 2 = s := by rw [sq]
      rw [hs2]
      have k1 : s ^ 2 * ‖∑ y ∈ freeIm g, af y (addPair g x y)‖ ^ 2 ≤
          s * ∑ y ∈ freeIm g, ‖af y (addPair g x y)‖ ^ 2 := by
        calc s ^ 2 * ‖∑ y ∈ freeIm g, af y (addPair g x y)‖ ^ 2
            ≤ s ^ 2 * (((N : ℝ) - q) * ∑ y ∈ freeIm g, ‖af y (addPair g x y)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hc1 (by positivity)
          _ = s * (((N : ℝ) - q) * s) * ∑ y ∈ freeIm g, ‖af y (addPair g x y)‖ ^ 2 := by ring
          _ = _ := by rw [tq, mul_one]
      have k2 : t ^ 2 * ‖∑ y ∈ (freeIm g).erase b, af y (addPair g x b)‖ ^ 2 ≤
          t * ∑ y, ‖af y (addPair g x b)‖ ^ 2 := by
        calc t ^ 2 * ‖∑ y ∈ (freeIm g).erase b, af y (addPair g x b)‖ ^ 2
            ≤ t ^ 2 * (((N : ℝ) - (q + 1 : ℕ)) *
                ∑ y ∈ (freeIm g).erase b, ‖af y (addPair g x b)‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hc2 (by positivity)
          _ = t * (((N : ℝ) - (q + 1 : ℕ)) * t) *
                ∑ y ∈ (freeIm g).erase b, ‖af y (addPair g x b)‖ ^ 2 := by ring
          _ = t * ∑ y ∈ (freeIm g).erase b, ‖af y (addPair g x b)‖ ^ 2 := by rw [tr, mul_one]
          _ ≤ _ := mul_le_mul_of_nonneg_left hsub ht0
      calc s * ‖_‖ ^ 2 ≤ s * (3 * (‖af b (addPair g x b)‖ ^ 2 +
            s ^ 2 * ‖∑ y ∈ freeIm g, af y (addPair g x y)‖ ^ 2 +
            t ^ 2 * ‖∑ y ∈ (freeIm g).erase b, af y (addPair g x b)‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left h3 t0
        _ ≤ s * (3 * (‖af b (addPair g x b)‖ ^ 2 +
            s * ∑ y ∈ freeIm g, ‖af y (addPair g x y)‖ ^ 2 +
            t * ∑ y, ‖af y (addPair g x b)‖ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ t0
          linarith
        _ = _ := by ring
    calc _ ≤ ∑ b ∈ freeIm g, 3 * s * (‖af b (addPair g x b)‖ ^ 2 +
          s * ∑ y ∈ freeIm g, ‖af y (addPair g x y)‖ ^ 2 +
          t * ∑ y, ‖af y (addPair g x b)‖ ^ 2) := Finset.sum_le_sum hb_bound
      _ = 3 * s * (∑ b ∈ freeIm g, ‖af b (addPair g x b)‖ ^ 2 +
          (((N : ℝ) - q) * s) * ∑ y ∈ freeIm g, ‖af y (addPair g x y)‖ ^ 2 +
          t * ∑ b ∈ freeIm g, ∑ y, ‖af y (addPair g x b)‖ ^ 2) := by
          rw [← Finset.mul_sum]
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            card_freeIm_real g q hgs, ← Finset.mul_sum]
          ring
      _ = _ := by rw [tq, one_mul, Finset.sum_comm (s := freeIm g)]; ring
  · have hz : ∀ b,
        ‖(∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) (g, b)‖ ^ 2 = 0 := by
      intro b; rw [comp2_V_zero q x af g b (fun c => hgs c.1)]; simp
    simp only [hz, Finset.sum_const_zero]
    apply mul_nonneg (by positivity)
    apply add_nonneg
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => by positivity))
    · exact mul_nonneg ht0 (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity)))

lemma diag_count (x : Fin N) (af : Fin N → Hil (PartialPerm N)) :
    ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x),
      ∑ b ∈ freeIm g, ‖af b (addPair g x b)‖ ^ 2 ≤ ∑ b, ‖af b‖ ^ 2 := by
  have e : ∀ g : PartialPerm N, ∑ b ∈ freeIm g, ‖af b (addPair g x b)‖ ^ 2 =
      ∑ b, if g.symm b = none then ‖af b (addPair g x b)‖ ^ 2 else 0 := by
    intro g; rw [← Finset.sum_filter, filter_symm_eq_freeIm]
  simp only [e]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro b _
  rw [count_fiber x b (fun f => ‖af b f‖ ^ 2), norm_sq_eq_sum']
  apply Finset.sum_le_sum; intro f _
  split_ifs
  · exact le_refl _
  · positivity

lemma comp2_row (q : ℕ) (hq : q + 1 < N) (x : Fin N) (af : Fin N → Hil (PartialPerm N))
    (haf : ∀ y, af y ∈ Kr N (q + 1)) :
    ‖∑ y, Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y)))‖ ^ 2 ≤
      3 * (ka N q * ka N q) * (2 + ka N (q + 1) * ka N (q + 1)) * ∑ y, ‖af y‖ ^ 2 := by
  obtain ⟨tq, tr, t0, t1⟩ := t_facts_q (N := N) q hq
  have ht0 : 0 ≤ ka N (q + 1) * ka N (q + 1) := mul_self_nonneg _
  have hV : ∑ y, Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))) =
      (∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) := rfl
  rw [norm_sq_pair, sum_split_x x (fun g => ∑ b, ‖_‖ ^ 2)]
  have h2 : ∑ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x), ∑ z ∈ freeIm h, ∑ b,
      ‖(∑ y, (Bim N (q + 1) (Lproj N (q + 1) (compM x y (af y))))) (addPair h x z, b)‖ ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro h hh; apply Finset.sum_eq_zero; intro z hz
    apply Finset.sum_eq_zero; intro b _
    rw [sum_apply', Finset.sum_eq_zero]
    · simp
    · intro y _
      exact comp2_zero_in q x y (af y) (haf y) h z b ((mem_ndom_iff h x).mp hh)
        ((mem_freeIm_iff h z).mp hz)
  rw [h2, add_zero]
  calc _ ≤ ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x),
        3 * (ka N q * ka N q) * (2 * ∑ b ∈ freeIm g, ‖af b (addPair g x b)‖ ^ 2 +
        ka N (q + 1) * ka N (q + 1) * ∑ y, ∑ b ∈ freeIm g, ‖af y (addPair g x b)‖ ^ 2) := by
        apply Finset.sum_le_sum; intro g hg
        exact comp2_row_g q hq x af haf g ((mem_ndom_iff g x).mp hg)
    _ = 3 * (ka N q * ka N q) * (2 * ∑ g ∈ Finset.univ.filter (fun g : PartialPerm N => NotInDom g x),
          ∑ b ∈ freeIm g, ‖af b (addPair g x b)‖ ^ 2 +
        ka N (q + 1) * ka N (q + 1) * ∑ y, ∑ g ∈ Finset.univ.filter
          (fun g : PartialPerm N => NotInDom g x), ∑ b ∈ freeIm g, ‖af y (addPair g x b)‖ ^ 2) := by
        rw [Finset.mul_sum]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 2
        rw [Finset.sum_comm]
    _ ≤ 3 * (ka N q * ka N q) * (2 * ∑ y, ‖af y‖ ^ 2 +
        ka N (q + 1) * ka N (q + 1) * ∑ y, ‖af y‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_left (diag_count x af) (by norm_num)
        · apply mul_le_mul_of_nonneg_left _ ht0
          apply Finset.sum_le_sum; intro y _
          exact split_le_norm x (af y)
    _ = _ := by ring

/-! ### The four components of `Θ` -/

lemma injFour_apply {X : Type} [Fintype X] [DecidableEq X] (i : Fin 4) (w : Hil X) (j : Fin 4)
    (p : X) : (injFour i w) (j, p) = if j = i then w p else 0 := by
  rw [injFour, ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hj : j = i
  · subst hj
    rw [if_pos rfl, Finset.sum_eq_single p]
    · simp
    · intro p' _ hp; rw [if_neg (fun e => hp (Prod.mk.inj e).2.symm)]; simp
    · intro hp; exact absurd (Finset.mem_univ p) hp
  · rw [if_neg hj]
    apply Finset.sum_eq_zero; intro p' _
    rw [if_neg (fun e => hj (Prod.mk.inj e).1)]; simp

lemma norm_sq_injFour {X : Type} [Fintype X] [DecidableEq X] (u : Fin 4 → Hil X) :
    ‖∑ i, injFour i (u i)‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [norm_sq_eq_sum', Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro j _
  rw [norm_sq_eq_sum']
  apply Finset.sum_congr rfl; intro p _
  rw [sum_apply']
  simp only [injFour_apply]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The four component maps of `Θ_{y,r}` (before `Π_{K_r}`). -/
noncomputable def Tc (x y : Fin N) (r : ℕ) :
    Fin 4 → (Hil (PartialPerm N) →L[ℂ] Hil (PartialPerm N × Fin N)) :=
  ![(Bim N (r + 1)).comp ((Lproj N (r + 1)).comp (compM x y)),
    (Bdom N (r + 1)).comp ((Lproj N (r + 1)).comp (compM x y)),
    (Bim N r).comp ((Lproj N r).comp (compM x y)),
    (Bdom N r).comp ((Lproj N r).comp (compM x y))]

lemma Theta_apply (x y : Fin N) (r : ℕ) (v : Hil (PartialPerm N)) :
    Theta x y r v = ∑ i, injFour i (Tc x y r i (ProjK N r v)) := by
  rw [Fin.sum_univ_four]
  simp only [Theta, Tc, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]

lemma Theta_norm_sq (x y : Fin N) (r : ℕ) (v : Hil (PartialPerm N)) :
    ‖Theta x y r v‖ ^ 2 = ∑ i, ‖Tc x y r i (ProjK N r v)‖ ^ 2 := by
  rw [Theta_apply, norm_sq_injFour]

lemma Theta_sum_norm_sq (x : Fin N) (r : ℕ) (v : Fin N → Hil (PartialPerm N)) :
    ‖∑ y, Theta x y r (v y)‖ ^ 2 = ∑ i, ‖∑ y, Tc x y r i (ProjK N r (v y))‖ ^ 2 := by
  have : ∑ y, Theta x y r (v y) = ∑ i, injFour i (∑ y, Tc x y r i (ProjK N r (v y))) := by
    simp only [Theta_apply, map_sum]
    rw [Finset.sum_comm]
  rw [this, norm_sq_injFour]

lemma Tc0 (x y : Fin N) (r : ℕ) (a : Hil (PartialPerm N)) :
    Tc x y r 0 a = Bim N (r + 1) (Lproj N (r + 1) (compM x y a)) := rfl
lemma Tc1 (x y : Fin N) (r : ℕ) (a : Hil (PartialPerm N)) :
    Tc x y r 1 a = Bdom N (r + 1) (Lproj N (r + 1) (compM x y a)) := rfl
lemma Tc2 (x y : Fin N) (r : ℕ) (a : Hil (PartialPerm N)) :
    Tc x y r 2 a = Bim N r (Lproj N r (compM x y a)) := rfl
lemma Tc3 (x y : Fin N) (r : ℕ) (a : Hil (PartialPerm N)) :
    Tc x y r 3 a = Bdom N r (Lproj N r (compM x y a)) := rfl

lemma norm_sum_vec_sq_le {E : Type*} [NormedAddCommGroup E] (w : Fin N → E) :
    ‖∑ y, w y‖ ^ 2 ≤ (N : ℝ) * ∑ y, ‖w y‖ ^ 2 := by
  have h1 := norm_sum_le (Finset.univ : Finset (Fin N)) w
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i => ‖w i‖)
  have h0 : 0 ≤ ‖∑ y, w y‖ := norm_nonneg _
  rw [Finset.card_univ, Fintype.card_fin] at h2
  calc ‖∑ y, w y‖ ^ 2 ≤ (∑ y, ‖w y‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

lemma fam_bound {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] (w : Fin N → E)
    (a : Fin N → F) (κ : ℝ) (hκ : 0 ≤ κ) (h : ∀ y, ‖w y‖ ^ 2 ≤ κ * ‖a y‖ ^ 2) :
    ‖∑ y, w y‖ ^ 2 ≤ (N : ℝ) * κ * ∑ y, ‖a y‖ ^ 2 := by
  calc ‖∑ y, w y‖ ^ 2 ≤ (N : ℝ) * ∑ y, ‖w y‖ ^ 2 := norm_sum_vec_sq_le w
    _ ≤ (N : ℝ) * ∑ y, κ * ‖a y‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun y _ => h y)) (by positivity)
    _ = _ := by rw [← Finset.mul_sum]; ring

lemma Bim_zero : Bim N 0 = 0 := rfl
lemma Bdom_zero : Bdom N 0 = 0 := rfl

/-! ### Final arithmetic -/

lemma arith_basic (m t s : ℝ) (hm : 1 ≤ m) (ht : m * t = 1) (hs : (m + 1) * s = 1) :
    0 < t ∧ t ≤ 1 ∧ 0 < s ∧ s ≤ 1 ∧ t = s + s * t ∧ s * m = 1 - s := by
  have ht0 : 0 < t := by
    by_contra h; have h' := le_of_not_gt h; nlinarith
  have hs0 : 0 < s := by
    by_contra h; have h' := le_of_not_gt h; nlinarith
  refine ⟨ht0, by nlinarith, hs0, by nlinarith, ?_, by linarith⟩
  have : s * m * t + s * t = ((m + 1) * s) * t := by ring
  rw [hs, one_mul] at this
  have h2 : s * m * t = s := by rw [mul_assoc, ht, mul_one]
  linarith

lemma arith_T0 (m r t : ℝ) (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hrm : r ≤ m) (ht : m * t = 1)
    (ht0 : 0 < t) (ht1 : t ≤ 1) : (m + r) * (t ^ 2 * (1 - t)) ≤ 2 * t * (1 - t) := by
  have hc : 0 ≤ t ^ 2 * (1 - t) := mul_nonneg (by positivity) (by linarith)
  calc (m + r) * (t ^ 2 * (1 - t)) ≤ (2 * m) * (t ^ 2 * (1 - t)) :=
        mul_le_mul_of_nonneg_right (by linarith) hc
    _ = 2 * t * (1 - t) * (m * t) := by ring
    _ = _ := by rw [ht, mul_one]

lemma arith_T3 (m r t s : ℝ) (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hrm : r ≤ m) (ht : m * t = 1)
    (hs : (m + 1) * s = 1) : (m + r) * (s * t ^ 2 + s ^ 3 * r) ≤ 2 * t := by
  obtain ⟨ht0, ht1, hs0, hs1, hts, hsm⟩ := arith_basic m t s hm ht hs
  have h1 : (m + r) * (s * t ^ 2 + s ^ 3 * r) ≤ (2 * m) * (s * t ^ 2 + s ^ 3 * m) := by
    apply mul_le_mul (by linarith) (by nlinarith [pow_pos hs0 3]) (by positivity) (by positivity)
  have h2 : (2 * m) * (s * t ^ 2 + s ^ 3 * m) = 2 * s * t * (m * t) + 2 * s * (s * m) ^ 2 := by ring
  rw [ht, hsm] at h2
  have h3 : s * (1 - s) ^ 2 ≤ s := by
    have : (1 - s) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  nlinarith

lemma arith_col (m r t s : ℝ) (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hrm : r ≤ m) (ht : m * t = 1)
    (hs : (m + 1) * s = 1) :
    (m + r) * (t ^ 2 * (1 - t)) + (t ^ 2 * (1 - t) ^ 2 + 4 * t ^ 3) * r +
      2 * s * (1 - s + t) + (m + r) * (s * t ^ 2 + s ^ 3 * r) ≤ 8 * t := by
  obtain ⟨ht0, ht1, hs0, hs1, hts, hsm⟩ := arith_basic m t s hm ht hs
  have e0 := arith_T0 m r t hm hr0 hrm ht ht0 ht1
  have e3 := arith_T3 m r t s hm hr0 hrm ht hs
  have e1 : (t ^ 2 * (1 - t) ^ 2 + 4 * t ^ 3) * r ≤ t * (1 - t) ^ 2 + 4 * t ^ 2 := by
    have hc : 0 ≤ t ^ 2 * (1 - t) ^ 2 + 4 * t ^ 3 := by positivity
    calc (t ^ 2 * (1 - t) ^ 2 + 4 * t ^ 3) * r ≤ (t ^ 2 * (1 - t) ^ 2 + 4 * t ^ 3) * m :=
          mul_le_mul_of_nonneg_left hrm hc
      _ = (t * (1 - t) ^ 2 + 4 * t ^ 2) * (m * t) := by ring
      _ = _ := by rw [ht, mul_one]
  have e2 : 2 * s * (1 - s + t) ≤ 2 * t := by nlinarith
  nlinarith

lemma arith_row (m r t s : ℝ) (hm : 1 ≤ m) (hr0 : 0 ≤ r) (hrm : r ≤ m) (ht : m * t = 1)
    (hs : (m + 1) * s = 1) :
    (m + r) * (t ^ 2 * (1 - t)) + (m + r) * (t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * r) +
      3 * s * (2 + t) + (m + r) * (s * t ^ 2 + s ^ 3 * r) ≤ 22 * t := by
  obtain ⟨ht0, ht1, hs0, hs1, hts, hsm⟩ := arith_basic m t s hm ht hs
  have e0 := arith_T0 m r t hm hr0 hrm ht ht0 ht1
  have e3 := arith_T3 m r t s hm hr0 hrm ht hs
  have e1 : (m + r) * (t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * r) ≤
      2 * t * (1 - t) ^ 2 + 8 * t ^ 2 := by
    have h1 : (m + r) * (t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * r) ≤
        (2 * m) * (t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * m) := by
      apply mul_le_mul (by linarith) (by nlinarith [pow_pos ht0 4]) (by positivity) (by positivity)
    have h2 : (2 * m) * (t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * m) =
        (2 * t * (1 - t) ^ 2 + 4 * t ^ 2) * (m * t) + 4 * t ^ 2 * (m * t) ^ 2 := by ring
    rw [ht] at h2
    linarith
  have e2 : 3 * s * (2 + t) ≤ 6 * t := by nlinarith
  nlinarith

/-! ### Assembly -/

lemma sum_const_bound (F : Fin N → ℝ) (c : ℝ) (h : ∀ y, F y ≤ c) : ∑ y, F y ≤ (N : ℝ) * c := by
  calc ∑ y, F y ≤ ∑ _y : Fin N, c := Finset.sum_le_sum (fun y _ => h y)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma main_col_vec (r : ℕ) (hrN : r < N) (hrm : (r : ℝ) ≤ (N : ℝ) - r) (x : Fin N)
    (v : Hil (PartialPerm N)) :
    ∑ y, ‖Theta x y r v‖ ^ 2 ≤ 8 * (ka N r * ka N r) * ‖v‖ ^ 2 := by
  set a := ProjK N r v with hadef
  have ha : a ∈ Kr N r := Submodule.starProjection_apply_mem _ _
  have hav : ‖a‖ ≤ ‖v‖ := Submodule.norm_starProjection_apply_le _ _
  have hav2 : ‖a‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hav 2
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hrN
  have h8 : 0 ≤ 8 * (ka N r * ka N r) := by positivity
  suffices hs : ∑ y, ‖Theta x y r v‖ ^ 2 ≤ 8 * (ka N r * ka N r) * ‖a‖ ^ 2 by
    exact hs.trans (mul_le_mul_of_nonneg_left hav2 h8)
  simp only [Theta_norm_sq]
  rw [Finset.sum_comm, Fin.sum_univ_four]
  simp only [Tc0, Tc1, Tc2, Tc3]
  have B0 := sum_const_bound _ _ (fun y => comp0_bound r hrN x y a ha)
  have B1 := comp1_col r hrN x a ha
  set t := ka N r * ka N r with htdef
  cases r with
  | zero =>
    simp only [Bim_zero, Bdom_zero, ContinuousLinearMap.zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
    have hN : (N : ℝ) * t = 1 := by simpa using tm
    have hB1 : ((t ^ 2 * (1 - t) ^ 2 + 4 * t ^ 3) * ((0 : ℕ) : ℝ) * ‖a‖ ^ 2) = 0 := by simp
    rw [hB1] at B1
    have : (N : ℝ) * (t ^ 2 * (1 - t) * ‖a‖ ^ 2) = t * (1 - t) * ‖a‖ ^ 2 * (N * t) := by ring
    rw [this, hN, mul_one] at B0
    have ha2 : 0 ≤ ‖a‖ ^ 2 := by positivity
    nlinarith
  | succ q =>
    have B2 := comp2_col q hrN x a ha
    have B3 := sum_const_bound _ _ (fun y => comp3_bound q x y a ha)
    obtain ⟨tq, tr, s0, s1⟩ := t_facts_q (N := N) q hrN
    set s := ka N q * ka N q with hsdef
    have hm : (1 : ℝ) ≤ (N : ℝ) - ((q + 1 : ℕ) : ℝ) := by
      have : ((q + 1 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hrN
      push_cast at this ⊢; linarith
    have hr0 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
    have hms : ((N : ℝ) - ((q + 1 : ℕ) : ℝ) + 1) * s = 1 := by
      have : (N : ℝ) - ((q + 1 : ℕ) : ℝ) + 1 = (N : ℝ) - q := by push_cast; ring
      rw [this, tq]
    have key := arith_col ((N : ℝ) - ((q + 1 : ℕ) : ℝ)) ((q + 1 : ℕ) : ℝ) t s hm hr0 hrm tr hms
    have hNm : (N : ℝ) = ((N : ℝ) - ((q + 1 : ℕ) : ℝ)) + ((q + 1 : ℕ) : ℝ) := by ring
    have ha2 : 0 ≤ ‖a‖ ^ 2 := by positivity
    have e3 : ((ka N q * (ka N (q + 1) * ka N (q + 1))) ^ 2 +
        (ka N q * (ka N q * ka N q)) ^ 2 * (q + 1)) * ‖a‖ ^ 2 =
        (s * t ^ 2 + s ^ 3 * ((q + 1 : ℕ) : ℝ)) * ‖a‖ ^ 2 := by
      rw [hsdef, htdef]; push_cast; ring
    have B3' : ∑ y, ‖Bdom N (q + 1) (Lproj N (q + 1) (compM x y a))‖ ^ 2 ≤
        (N : ℝ) * ((s * t ^ 2 + s ^ 3 * ((q + 1 : ℕ) : ℝ)) * ‖a‖ ^ 2) := by
      have := B3; rw [e3] at this; exact this
    have B0' : ∑ y, ‖Bim N (q + 1 + 1) (Lproj N (q + 1 + 1) (compM x y a))‖ ^ 2 ≤
        (N : ℝ) * (t ^ 2 * (1 - t) * ‖a‖ ^ 2) := B0
    have B2' : ∑ y, ‖Bim N (q + 1) (Lproj N (q + 1) (compM x y a))‖ ^ 2 ≤
        2 * s * (1 - s + t) * ‖a‖ ^ 2 := B2
    have hfin : (N : ℝ) * (t ^ 2 * (1 - t) * ‖a‖ ^ 2) +
        (t ^ 2 * (1 - t) ^ 2 + 4 * t ^ 3) * ((q + 1 : ℕ) : ℝ) * ‖a‖ ^ 2 +
        2 * s * (1 - s + t) * ‖a‖ ^ 2 +
        (N : ℝ) * ((s * t ^ 2 + s ^ 3 * ((q + 1 : ℕ) : ℝ)) * ‖a‖ ^ 2) ≤ 8 * t * ‖a‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right key ha2
      rw [← hNm] at this
      nlinarith
    linarith

lemma main_row_vec (r : ℕ) (hrN : r < N) (hrm : (r : ℝ) ≤ (N : ℝ) - r) (x : Fin N)
    (v : Fin N → Hil (PartialPerm N)) :
    ‖∑ y, Theta x y r (v y)‖ ^ 2 ≤ 22 * (ka N r * ka N r) * ∑ y, ‖v y‖ ^ 2 := by
  set a := fun y => ProjK N r (v y) with hadef
  have ha : ∀ y, a y ∈ Kr N r := fun y => Submodule.starProjection_apply_mem _ _
  have hav2 : ∑ y, ‖a y‖ ^ 2 ≤ ∑ y, ‖v y‖ ^ 2 := by
    apply Finset.sum_le_sum; intro y _
    exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2
  obtain ⟨t0, t1, tm⟩ := t_facts (N := N) r hrN
  have h22 : 0 ≤ 22 * (ka N r * ka N r) := by positivity
  suffices hs : ‖∑ y, Theta x y r (v y)‖ ^ 2 ≤ 22 * (ka N r * ka N r) * ∑ y, ‖a y‖ ^ 2 by
    exact hs.trans (mul_le_mul_of_nonneg_left hav2 h22)
  rw [Theta_sum_norm_sq, Fin.sum_univ_four]
  simp only [Tc0, Tc1, Tc2, Tc3]
  set t := ka N r * ka N r with htdef
  have hA : 0 ≤ ∑ y, ‖a y‖ ^ 2 := Finset.sum_nonneg (fun _ _ => by positivity)
  have hk0 : 0 ≤ t ^ 2 * (1 - t) := mul_nonneg (by positivity) (by linarith)
  have B0 := fam_bound (fun y => Bim N (r + 1) (Lproj N (r + 1) (compM x y (a y)))) a _ hk0
    (fun y => comp0_bound r hrN x y (a y) (ha y))
  have hk1 : 0 ≤ t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * r := by positivity
  have B1 := fam_bound (fun y => Bdom N (r + 1) (Lproj N (r + 1) (compM x y (a y)))) a _ hk1
    (fun y => comp1_row r hrN x y (a y) (ha y))
  cases r with
  | zero =>
    simp only [Bim_zero, Bdom_zero, ContinuousLinearMap.zero_apply, Finset.sum_const_zero,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have hN : (N : ℝ) * t = 1 := by simpa using tm
    have e0 : (N : ℝ) * (t ^ 2 * (1 - t)) = t * (1 - t) := by
      rw [show (N : ℝ) * (t ^ 2 * (1 - t)) = t * (1 - t) * (N * t) by ring, hN, mul_one]
    have e1 : (N : ℝ) * (t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * ((0 : ℕ) : ℝ)) =
        t * (1 - t) ^ 2 + 2 * t ^ 2 := by
      rw [show (N : ℝ) * (t ^ 2 * (1 - t) ^ 2 + 2 * t ^ 3 + 2 * t ^ 4 * ((0 : ℕ) : ℝ)) =
        (t * (1 - t) ^ 2 + 2 * t ^ 2) * (N * t) by push_cast; ring, hN, mul_one]
    rw [e0] at B0
    rw [e1] at B1
    have : t * (1 - t) + (t * (1 - t) ^ 2 + 2 * t ^ 2) ≤ 22 * t := by nlinarith
    nlinarith
  | succ q =>
    obtain ⟨tq, tr, s0, s1⟩ := t_facts_q (N := N) q hrN
    set s := ka N q * ka N q with hsdef
    have B2 := comp2_row q hrN x a ha
    have hk3 : 0 ≤ (ka N q * (ka N (q + 1) * ka N (q + 1))) ^ 2 +
        (ka N q * (ka N q * ka N q)) ^ 2 * (q + 1) := by positivity
    have B3 := fam_bound (fun y => Bdom N (q + 1) (Lproj N (q + 1) (compM x y (a y)))) a _ hk3
      (fun y => comp3_bound q x y (a y) (ha y))
    have e3 : (ka N q * (ka N (q + 1) * ka N (q + 1))) ^ 2 +
        (ka N q * (ka N q * ka N q)) ^ 2 * (q + 1) = s * t ^ 2 + s ^ 3 * ((q + 1 : ℕ) : ℝ) := by
      rw [hsdef, htdef]; push_cast; ring
    rw [e3] at B3
    have hm : (1 : ℝ) ≤ (N : ℝ) - ((q + 1 : ℕ) : ℝ) := by
      have : ((q + 1 + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hrN
      push_cast at this ⊢; linarith
    have hr0 : (0 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by positivity
    have hms : ((N : ℝ) - ((q + 1 : ℕ) : ℝ) + 1) * s = 1 := by
      have : (N : ℝ) - ((q + 1 : ℕ) : ℝ) + 1 = (N : ℝ) - q := by push_cast; ring
      rw [this, tq]
    have key := arith_row ((N : ℝ) - ((q + 1 : ℕ) : ℝ)) ((q + 1 : ℕ) : ℝ) t s hm hr0 hrm tr hms
    have hNm : (N : ℝ) = ((N : ℝ) - ((q + 1 : ℕ) : ℝ)) + ((q + 1 : ℕ) : ℝ) := by ring
    rw [← hNm] at key
    have B2' : ‖∑ y, Bim N (q + 1) (Lproj N (q + 1) (compM x y (a y)))‖ ^ 2 ≤
        3 * s * (2 + t) * ∑ y, ‖a y‖ ^ 2 := B2
    have := mul_le_mul_of_nonneg_right key hA
    nlinarith

end L413

open L413 in
/-- Lemma 4.13 (Carolan, Majenz, arXiv:2609.28469), eq. (52), with `m = N − r`. -/
theorem solution {N r : ℕ} (hr : (r : ℝ) ≤ (N : ℝ) - r) (x : Fin N) :
    Col (fun y => Theta x y r) ^ 2 ≤ 8 / ((N : ℝ) - r) ∧
    Row (fun y => Theta x y r) ^ 2 ≤ 22 / ((N : ℝ) - r) := by
  have hN : 0 < N := Fin.pos x
  have hrN : r < N := by
    have h1 : ((2 * r : ℕ) : ℝ) ≤ N := by push_cast; linarith
    have h2 : 2 * r ≤ N := by exact_mod_cast h1
    omega
  obtain ⟨t0, t1, tm⟩ := L413.t_facts (N := N) r hrN
  have hm : 0 < (N : ℝ) - r := by
    have : (r : ℝ) < N := by exact_mod_cast hrN
    linarith
  have ht : L413.ka N r * L413.ka N r = 1 / ((N : ℝ) - r) := by
    rw [eq_div_iff hm.ne']; linarith [tm]
  have e8 : 8 / ((N : ℝ) - r) = 8 * (L413.ka N r * L413.ka N r) := by
    rw [ht]; ring
  have e22 : 22 / ((N : ℝ) - r) = 22 * (L413.ka N r * L413.ka N r) := by
    rw [ht]; ring
  constructor
  · rw [e8]
    apply L413.Col_sq_le _ _ (by positivity)
    intro v
    exact L413.main_col_vec r hrN hr x v
  · rw [e22]
    apply L413.Row_sq_le _ _ (by positivity)
    intro v
    exact L413.main_row_vec r hrN hr x v
