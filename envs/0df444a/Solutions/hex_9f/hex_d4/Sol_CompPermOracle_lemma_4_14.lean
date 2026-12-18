-- Prove2me | solution 1 for CompPermOracle.lemma_4_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:56:35.704593+00:00
-- url     : https://prove2.me/submissions/be649b50-5384-4e43-96ce-7329844067ac

import Mathlib
import Definitions.hex_91.hex_e1.Def_CompPermOracle_opTensor
import Definitions.hex_da.hex_fa.Def_CompPermOracle_PartialPerm
import Definitions.hex_40.hex_32.Def_CompPermOracle_swapOp
import Definitions.hex_79.hex_42.Def_CompPermOracle_cpO
import Definitions.hex_0d.hex_ed.Def_CompPermOracle_Levels
import Definitions.hex_af.hex_2a.Def_CompPermOracle_oneQuery

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open CompPermOracle

namespace L414Aux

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

lemma compM_inner_Kr (r : ℕ) (x y : Fin N) (a c : Hil (PartialPerm N)) (ha : a ∈ Kr N r)
    (hc : c ∈ Kr N r) :
    inner ℂ c (compM x y a) =
      (∑ f ∈ (levelSet N r).filter (fun f => f x = some y), (starRingEnd ℂ) (c f) * a f) +
      ((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) *
        ∑ f ∈ (levelSet N r).filter (fun f => NotInDom f x ∧ NotInIm f y),
          (starRingEnd ℂ) (c f) * a f := by
  rw [compM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint,
    ← ContinuousLinearMap.adjoint_inner_left, compressU_adjoint, compress_Kr_eq r x c hc]
  set w := assertL x y (compressU x a) with hw
  rw [inner_add_left, sum_inner, sum_inner]
  simp only [inner_smul_left, inner_ket_left, inner_plus]
  congr 1
  · -- the `R¹¹` part
    rw [Finset.sum_filter, levelSet, Finset.filter_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    rw [hw, assertL_coeff]
    by_cases hf : size f = r
    · by_cases hx : NotInDom f x
      · have hx' : f x = none := hx
        rw [if_neg (not_not.mpr hx)]
        simp [levelSet, hf, hx']
      · rw [if_pos hx, compress_Kr_in r x a ha f hf hx]
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hfy : f x = some y
        · rw [if_pos hfy, if_pos ⟨hf, hfy⟩]
        · rw [if_neg hfy, if_neg (fun h => hfy h.2), mul_zero]
    · rw [Kr_support r c hc f hf]
      simp [levelSet, hf]
  · -- the `R⁰⁰` part
    rw [Finset.mul_sum, Finset.sum_filter, levelSet, Finset.filter_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    by_cases hhx : NotInDom h x
    · rw [if_pos hhx]
      have hhx' : h x = none := hhx
      by_cases hh : size h = r
      · -- evaluate `w` on `h[x ↦ b]`
        have hwb : ∀ b ∈ freeIm h, w (addPair h x b) =
            if b = y then ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * a h else 0 := by
          intro b hb
          have hb' : h.symm b = none := (Finset.mem_filter.mp hb).2
          rw [hw, assertL_coeff, addPair_apply_self h x b hhx' hb']
          by_cases hby : b = y
          · subst hby
            rw [if_pos rfl, if_pos rfl, compress_Kr_coeff r x a ha,
              Kr_support r a ha _ (by rw [size_addPair h x b hhx' hb']; omega), zero_sub]
            rw [Finset.sum_eq_single h]
            · rw [v_coeff, if_neg (fun e => by
                have := congrArg size e; rw [size_addPair h x b hhx' hb'] at this; omega)]
              rw [Finset.sum_eq_single b]
              · simp; ring
              · intro b' hb'' hne
                rw [if_neg]
                intro e
                have := congrArg (fun g => g x) e
                rw [addPair_apply_self h x b hhx' hb',
                  addPair_apply_self h x b' hhx' (Finset.mem_filter.mp hb'').2] at this
                exact hne (Option.some.inj this).symm
              · intro hn; exact absurd hb hn
            · intro h' hh' hne
              have hh'x : h' x = none := (Finset.mem_filter.mp hh').2
              by_cases hs : size h' = r
              · rw [v_coeff, if_neg (fun e => by
                    have := congrArg size e; rw [size_addPair h x b hhx' hb'] at this; omega)]
                rw [Finset.sum_eq_zero, mul_zero, sub_zero, mul_zero]
                intro b' hb''
                rw [if_neg]
                intro e
                exact hne (addPair_inj h' h x b' b hh'x hhx' (Finset.mem_filter.mp hb'').2 hb' e.symm)
              · rw [Kr_support r a ha h' hs, zero_mul]
            · intro hn; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ h, hhx⟩) hn
          · rw [if_neg (fun e => hby (Option.some.inj e)), if_neg hby]
        rw [Finset.sum_congr rfl hwb, Finset.sum_ite_eq']
        have hcard : ((freeIm h).card : ℝ) = (N : ℝ) - r := by
          rw [card_freeIm, Nat.cast_sub (by have := size_lt_of_notInDom h x hhx; omega), hh]
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hy : h.symm y = none
        · have hy' : y ∈ freeIm h := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
          rw [if_pos hy', if_pos ⟨hh, hhx, hy⟩]
          have hpos : (0 : ℝ) < (freeIm h).card := card_freeIm_pos h x hhx
          have hsq : ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ *
              ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ = ((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, hcard]
            push_cast; rfl
          calc (starRingEnd ℂ) (c h) * (((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ *
                (((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * a h))
              = ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ *
                  ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ * ((starRingEnd ℂ) (c h) * a h) := by
                ring
            _ = _ := by rw [hsq]
        · have hy' : y ∉ freeIm h := fun hm => hy (Finset.mem_filter.mp hm).2
          rw [if_neg hy', if_neg (fun h' => hy h'.2.2)]
          simp
      · rw [Kr_support r c hc h hh]
        simp [levelSet, hh]
    · rw [if_neg hhx]
      rw [if_neg (fun h' => hhx h'.2.1)]

lemma inner_eq_sum (c w : Hil (PartialPerm N)) :
    inner ℂ c w = ∑ f, (starRingEnd ℂ) (c f) * w f := by
  conv_lhs => rw [eq_sum_ket c]
  rw [sum_inner]
  simp only [inner_smul_left, inner_ket_left]

lemma sel_inner (s : Finset (PartialPerm N)) (c a : Hil (PartialPerm N)) :
    inner ℂ c ((∑ f ∈ s, ketBra (ket f) (ket f)) a) = ∑ f ∈ s, (starRingEnd ℂ) (c f) * a f := by
  rw [ContinuousLinearMap.sum_apply, inner_sum]
  apply Finset.sum_congr rfl
  intro f _
  rw [ketBra_apply, inner_ket_left, inner_smul_right, ← inner_conj_symm, inner_ket_left, mul_comm]

theorem part1 (r : ℕ) (x y : Fin N) : ∀ a ∈ Kr N r, ∀ c ∈ Kr N r,
    inner ℂ c (Lproj N r (compM x y (Lproj N r a))) =
      inner ℂ c ((((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) • selR00 x y r + selR11 x y r) a) := by
  intro a ha c hc
  have hLa : Lproj N r a = a := by
    ext g
    rw [Lproj_coeff]
    split_ifs with hg
    · rfl
    · exact (Kr_support r a ha g hg).symm
  have hLc : ∀ w, inner ℂ c (Lproj N r w) = inner ℂ c w := by
    intro w
    rw [inner_eq_sum, inner_eq_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [Lproj_coeff]
    split_ifs with hg
    · rfl
    · rw [Kr_support r c hc g hg]; simp
  rw [hLa, hLc, compM_inner_Kr r x y a c ha hc, ContinuousLinearMap.add_apply, inner_add_right,
    ContinuousLinearMap.smul_apply, inner_smul_right, selR00, selR11, sel_inner, sel_inner]
  ring

/-! ### The pseudo-inverse `G⁺ = cfc (·⁻¹) G` -/

section GInv

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma spec_finite (T : Hil ι →L[ℂ] Hil ι) : (spectrum ℝ T).Finite := by
  have e := AlgEquiv.spectrum_eq
    (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv).restrictScalars ℝ)
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm T)
  have h2 : (((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).toAlgEquiv).restrictScalars ℝ)
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm T) = T := by
    simp
  rw [h2] at e
  rw [e]
  exact Matrix.finite_real_spectrum

lemma cont_any (T : Hil ι →L[ℂ] Hil ι) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ T) :=
  (spec_finite T).continuousOn f

lemma cfc_mul' (T : Hil ι →L[ℂ] Hil ι) (f g : ℝ → ℝ) :
    cfc f T * cfc g T = cfc (fun x => f x * g x) T :=
  (cfc_mul f g T (cont_any T f) (cont_any T g)).symm

lemma cfc_eq_self (T : Hil ι →L[ℂ] Hil ι) (hT : IsSelfAdjoint T) : cfc (fun x : ℝ => x) T = T :=
  cfc_id' ℝ T

/-- `T T⁺ T = T`. -/
lemma pinv_1 (T : Hil ι →L[ℂ] Hil ι) (hT : IsSelfAdjoint T) :
    T * cfc (fun x : ℝ => x⁻¹) T * T = T := by
  have e : cfc (fun x : ℝ => x) T = T := cfc_eq_self T hT
  calc T * cfc (fun x : ℝ => x⁻¹) T * T
      = cfc (fun x : ℝ => x) T * cfc (fun x : ℝ => x⁻¹) T * cfc (fun x : ℝ => x) T := by rw [e]
    _ = cfc (fun x : ℝ => x * x⁻¹ * x) T := by rw [cfc_mul', cfc_mul']
    _ = cfc (fun x : ℝ => x) T := by
        apply cfc_congr
        intro x _
        by_cases hx : x = 0
        · simp [hx]
        · field_simp
    _ = T := e

/-- `T⁺ = T⁺ T⁺ T`. -/
lemma pinv_2 (T : Hil ι →L[ℂ] Hil ι) (hT : IsSelfAdjoint T) :
    cfc (fun x : ℝ => x⁻¹) T * cfc (fun x : ℝ => x⁻¹) T * T = cfc (fun x : ℝ => x⁻¹) T := by
  have e : cfc (fun x : ℝ => x) T = T := cfc_eq_self T hT
  calc cfc (fun x : ℝ => x⁻¹) T * cfc (fun x : ℝ => x⁻¹) T * T
      = cfc (fun x : ℝ => x⁻¹) T * cfc (fun x : ℝ => x⁻¹) T * cfc (fun x : ℝ => x) T := by rw [e]
    _ = cfc (fun x : ℝ => x⁻¹ * x⁻¹ * x) T := by rw [cfc_mul', cfc_mul']
    _ = cfc (fun x : ℝ => x⁻¹) T := by
        apply cfc_congr
        intro x _
        by_cases hx : x = 0
        · simp [hx]
        · field_simp

/-- `T T⁺ = T⁺ T`. -/
lemma pinv_comm (T : Hil ι →L[ℂ] Hil ι) (hT : IsSelfAdjoint T) :
    T * cfc (fun x : ℝ => x⁻¹) T = cfc (fun x : ℝ => x⁻¹) T * T := by
  have e : cfc (fun x : ℝ => x) T = T := cfc_eq_self T hT
  calc T * cfc (fun x : ℝ => x⁻¹) T
      = cfc (fun x : ℝ => x) T * cfc (fun x : ℝ => x⁻¹) T := by rw [e]
    _ = cfc (fun x : ℝ => x * x⁻¹) T := by rw [cfc_mul']
    _ = cfc (fun x : ℝ => x⁻¹ * x) T := by
        apply cfc_congr
        intro x _
        ring
    _ = cfc (fun x : ℝ => x⁻¹) T * cfc (fun x : ℝ => x) T := by rw [cfc_mul']
    _ = cfc (fun x : ℝ => x⁻¹) T * T := by rw [e]

/-- `T T⁺` is idempotent. -/
lemma pinv_idem (T : Hil ι →L[ℂ] Hil ι) (hT : IsSelfAdjoint T) :
    T * cfc (fun x : ℝ => x⁻¹) T * (T * cfc (fun x : ℝ => x⁻¹) T) = T * cfc (fun x : ℝ => x⁻¹) T := by
  rw [← mul_assoc, pinv_1 T hT]

lemma pinv_sa (T : Hil ι →L[ℂ] Hil ι) : IsSelfAdjoint (cfc (fun x : ℝ => x⁻¹) T) :=
  cfc_predicate _ _

end GInv

/-! ### Operator identities for `Γ_r`, `G_r`, `G_r⁺`, `V_r` -/

section Ops

variable (r : ℕ)

lemma Lproj_Kr (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) : Lproj N r a = a := by
  ext g
  rw [Lproj_coeff]
  split_ifs with hg
  · rfl
  · exact (Kr_support r a ha g hg).symm

lemma part1' (x y : Fin N) (a c : Hil (PartialPerm N)) (ha : a ∈ Kr N r) (hc : c ∈ Kr N r) :
    inner ℂ c (Lproj N r (compM x y a)) =
      inner ℂ c ((((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) • selR00 x y r + selR11 x y r) a) := by
  have := part1 r x y a ha c hc
  rwa [Lproj_Kr r a ha] at this

lemma Pi_idem (v : Hil (Equiv.Perm (Fin N))) : ProjLevel N r (ProjLevel N r v) = ProjLevel N r v := by
  rw [ProjLevel, Submodule.starProjection_eq_self_iff]
  exact Submodule.starProjection_apply_mem _ _

lemma Pi_Gam (w : Hil (PartialPerm N)) : ProjLevel N r (Gam N r w) = Gam N r w := by
  rw [Gam, ContinuousLinearMap.comp_apply, Pi_idem]

lemma Pi_sa : ContinuousLinearMap.adjoint (ProjLevel N r) = ProjLevel N r := by
  have := isSelfAdjoint_starProjection (Hlevel N r)
  rw [ProjLevel]
  exact this

lemma Gam_adj_Pi (v : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (Gam N r) (ProjLevel N r v) = ContinuousLinearMap.adjoint (Gam N r) v := by
  have h : (ProjLevel N r).comp (Gam N r) = Gam N r := by
    ext1 w; rw [ContinuousLinearMap.comp_apply, Pi_Gam]
  have h2 := congrArg ContinuousLinearMap.adjoint h
  rw [ContinuousLinearMap.adjoint_comp, Pi_sa] at h2
  conv_rhs => rw [← h2]
  rw [ContinuousLinearMap.comp_apply]

lemma Gram_sa : IsSelfAdjoint (Gram N r) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, Gram, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint]

lemma Gram_Pi (v : Hil (Equiv.Perm (Fin N))) : Gram N r (ProjLevel N r v) = Gram N r v := by
  rw [Gram, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Gam_adj_Pi]

lemma Gi_Pi (v : Hil (Equiv.Perm (Fin N))) : GramInv N r (ProjLevel N r v) = GramInv N r v := by
  have h2 := pinv_2 (Gram N r) (Gram_sa r)
  have e : GramInv N r = cfc (fun x : ℝ => x⁻¹) (Gram N r) := rfl
  rw [← e] at h2
  rw [← h2, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, Gram_Pi]

lemma Vr_Pi (v : Hil (Equiv.Perm (Fin N))) : Vr N r (ProjLevel N r v) = Vr N r v := by
  rw [Vr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Gi_Pi]

lemma Vr_mem (v : Hil (Equiv.Perm (Fin N))) : Vr N r v ∈ Kr N r := by
  rw [Vr, ContinuousLinearMap.comp_apply]
  exact ⟨_, rfl⟩

/-- `P = G G⁺` satisfies `P Γ = Γ`. -/
lemma P_Gam (w : Hil (PartialPerm N)) : Gram N r (GramInv N r (Gam N r w)) = Gam N r w := by
  set G := Gram N r with hG
  set Gi := GramInv N r with hGi
  set Γ := Gam N r with hΓ
  have h1 : G * Gi * G = G := pinv_1 G (Gram_sa r)
  set D : Hil (Equiv.Perm (Fin N)) →L[ℂ] Hil (Equiv.Perm (Fin N)) := 1 - G * Gi with hD
  have hDG : D * G = 0 := by
    rw [hD, sub_mul, one_mul, h1, sub_self]
  have hcomm : G * Gi = Gi * G := pinv_comm G (Gram_sa r)
  have hGisa : ContinuousLinearMap.adjoint Gi = Gi :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (pinv_sa G)
  have hGsa : ContinuousLinearMap.adjoint G = G :=
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (Gram_sa r)
  have hDsa : ContinuousLinearMap.adjoint D = D := by
    rw [hD, map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.adjoint_comp, hGisa, hGsa, ← ContinuousLinearMap.mul_def, ← hcomm]
    rfl
  set A := D.comp Γ with hA
  have hAadj : ∀ u, ContinuousLinearMap.adjoint A u = 0 := by
    intro u
    have e : inner ℂ (ContinuousLinearMap.adjoint A u) (ContinuousLinearMap.adjoint A u) = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left]
      have hz : A (ContinuousLinearMap.adjoint A u) = 0 := by
        rw [hA, ContinuousLinearMap.adjoint_comp, hDsa]
        simp only [ContinuousLinearMap.comp_apply]
        have e2 : D (Γ (ContinuousLinearMap.adjoint Γ (D u))) = (D * G) (D u) := rfl
        rw [e2, hDG]
        rfl
      rw [hz, inner_zero_right]
    exact inner_self_eq_zero.mp e
  have hA0 : A = 0 := by
    have hadj : ContinuousLinearMap.adjoint A = 0 := by
      ext1 u; rw [hAadj u]; rfl
    rw [← ContinuousLinearMap.adjoint_adjoint A, hadj, map_zero]
  have := congrArg (fun T => T w) hA0
  simp only [hA, ContinuousLinearMap.comp_apply, hD, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.zero_apply] at this
  exact (sub_eq_zero.mp this).symm

lemma ProjLevel_completion' (f : PartialPerm N) (hf : size f < r) :
    ProjLevel N r (completion f) = 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [ProjLevel, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro u hu
  have hu2 : u ∈ (Hle N s)ᗮ := (Submodule.mem_inf.mp hu).2
  have hc : completion f ∈ Hle N s := Submodule.subset_span ⟨f, by omega, rfl⟩
  exact Submodule.inner_left_of_mem_orthogonal hc hu2

lemma Pi_Hle_range (v : Hil (Equiv.Perm (Fin N))) (hv : v ∈ Hle N r) :
    ∃ w, Gam N r w = ProjLevel N r v := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, hf, rfl⟩ := hu
    by_cases hfr : size f = r
    · exact ⟨ket f, by rw [Gam, ContinuousLinearMap.comp_apply, synth_ket, if_pos hfr]⟩
    · exact ⟨0, by rw [map_zero, ProjLevel_completion' r f (by omega)]⟩
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨w1, h1⟩ := hu
    obtain ⟨w2, h2⟩ := hv
    exact ⟨w1 + w2, by rw [map_add, map_add, h1, h2]⟩
  | smul c u _ hu =>
    obtain ⟨w1, h1⟩ := hu
    exact ⟨c • w1, by rw [map_smul, map_smul, h1]⟩

lemma P_eq_Pi (v : Hil (Equiv.Perm (Fin N))) : Gram N r (GramInv N r v) = ProjLevel N r v := by
  have hv : ProjLevel N r v ∈ Hle N r :=
    Hlevel_le_Hle r (Submodule.starProjection_apply_mem _ v)
  obtain ⟨w, hw⟩ := Pi_Hle_range r (ProjLevel N r v) hv
  rw [Pi_idem] at hw
  rw [← Gi_Pi, ← hw, P_Gam]

lemma ProjK_eq (u : Hil (PartialPerm N)) :
    ProjK N r u = ContinuousLinearMap.adjoint (Gam N r) (GramInv N r (Gam N r u)) := by
  rw [ProjK]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨_, rfl⟩
  · intro w hw
    obtain ⟨v, rfl⟩ := hw
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.adjoint_inner_right, map_sub]
    have e : Gam N r (ContinuousLinearMap.adjoint (Gam N r) (GramInv N r (Gam N r u))) =
        Gram N r (GramInv N r (Gam N r u)) := rfl
    rw [e, P_Gam, sub_self, inner_zero_left]

lemma Vr_Gam (u : Hil (PartialPerm N)) : Vr N r (Gam N r u) = ProjK N r u := by
  rw [ProjK_eq]; rfl

lemma F1 (x y : Fin N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ProjK N r (Lproj N r (compM x y (Vr N r ψ))) =
      ProjK N r ((((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) • selR00 x y r + selR11 x y r) (Vr N r ψ)) := by
  rw [← sub_eq_zero, ← map_sub, ProjK, Submodule.starProjection_apply_eq_zero_iff,
    Submodule.mem_orthogonal]
  intro c hc
  rw [inner_sub_right, part1' r x y _ c (Vr_mem r ψ) hc, sub_self]

end Ops

end L414Aux


open L414Aux in
/-- Lemma 4.14 (Carolan, Majenz, arXiv:2609.28469 (version of 2026-11-03, sha256 52ebc507…), p.23): eq. (69) and the two forms of eq. (70), with `m = N − r`.

**Formalization Note.** `G_r^{−1}` is the inverse on `ℋ_r` extended by `0` (`GramInv`). `h⁰_{y,r}` is
precomposed with `Π_r`, so (70) holds as an identity of operators on `𝒫`: every term vanishes off `ℋ_r`. -/
theorem solution {N r : ℕ} (x y : Fin N) :
    (∀ a ∈ Kr N r, ∀ c ∈ Kr N r,
      inner ℂ c (Lproj N r (compM x y (Lproj N r a))) =
        inner ℂ c (((((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) • selR00 x y r) + selR11 x y r) a)) ∧
    hZero x y r =
      (Vr N r).comp
        ((opH00 x y r + opH11 x y r - (opA x y r).comp (Gram N r)).comp (GramInv N r)) ∧
    hZero x y r =
      (Vr N r).comp
        ((opH00 x y r).comp (GramInv N r) + (opH11 x y r).comp (GramInv N r) - opA x y r) := by
  have hL : ∀ ψ, hZero x y r ψ = ProjK N r ((((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) • selR00 x y r +
      selR11 x y r) (Vr N r ψ)) - Vr N r (assertP x y (ProjLevel N r ψ)) := by
    intro ψ
    simp only [hZero, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    rw [Vr_Pi, Vr_Pi, F1]
  have hH00 : ∀ ψ, Vr N r (opH00 x y r (GramInv N r ψ)) =
      (((((N : ℝ) - r)⁻¹ : ℝ) : ℂ)) • ProjK N r (selR00 x y r (Vr N r ψ)) := by
    intro ψ
    simp only [opH00, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, map_smul]
    rw [Vr_Gam]
    rfl
  have hH11 : ∀ ψ, Vr N r (opH11 x y r (GramInv N r ψ)) = ProjK N r (selR11 x y r (Vr N r ψ)) := by
    intro ψ
    simp only [opH11, ContinuousLinearMap.comp_apply]
    rw [Vr_Gam]
    rfl
  have hA : ∀ ψ, Vr N r (opA x y r ψ) = Vr N r (assertP x y (ProjLevel N r ψ)) := by
    intro ψ
    simp only [opA, ContinuousLinearMap.comp_apply]
    rw [Vr_Pi]
  have hAG : ∀ ψ, Vr N r (opA x y r (Gram N r (GramInv N r ψ))) =
      Vr N r (assertP x y (ProjLevel N r ψ)) := by
    intro ψ
    rw [hA, P_eq_Pi, Pi_idem]
  have hR : ∀ v, ProjK N r ((((((N : ℝ) - r)⁻¹ : ℝ) : ℂ) • selR00 x y r + selR11 x y r) v) =
      (((((N : ℝ) - r)⁻¹ : ℝ) : ℂ)) • ProjK N r (selR00 x y r v) + ProjK N r (selR11 x y r v) := by
    intro v
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, map_add, map_smul]
  refine ⟨part1 r x y, ?_, ?_⟩
  · ext1 ψ
    rw [hL, hR]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub, map_add]
    rw [hH00, hH11, hAG]
  · ext1 ψ
    rw [hL, hR]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.add_apply, map_sub, map_add]
    rw [hH00, hH11, hA]
