-- Prove2me | solution 1 for CompPermOracle.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:50:13.747094+00:00
-- url     : https://prove2.me/submissions/ac190ebe-5208-4a85-9bd9-33a94c174a64

import Mathlib
import Definitions.hex_91.hex_e1.Def_CompPermOracle_opTensor
import Definitions.hex_da.hex_fa.Def_CompPermOracle_PartialPerm
import Definitions.hex_40.hex_32.Def_CompPermOracle_swapOp
import Definitions.hex_79.hex_42.Def_CompPermOracle_cpO
import Definitions.hex_0d.hex_ed.Def_CompPermOracle_Levels
import Theorems.hex_2d.hex_85.Thm_CompPermOracle_lemma_4_5

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open CompPermOracle

namespace L46Aux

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

/-! ### The intertwining relation `E M_{x,y} = Q_{x,y} E` on `K_r` -/

lemma Esyn_compM (x y : Fin N) (r : ℕ) (a : Hil (PartialPerm N)) (ha : a ∈ Kr N r) :
    Esyn (compM x y a) = assertP x y (Esyn a) := by
  rw [compM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, compressU_adjoint,
    Esyn_compress, compressU_apply, map_sub, map_sum, map_sub, map_sum]
  simp only [map_smul]
  have e : ∀ h ∈ Finset.univ.filter (fun h : PartialPerm N => NotInDom h x),
      inner ℂ (ket h - plusState x h) a • Esyn (assertL x y (ket h - plusState x h)) =
        -(a h • (if h.symm y = none then
          ((Real.sqrt ((freeIm h).card : ℝ) : ℂ))⁻¹ • completion (addPair h x y) else 0)) := by
    intro h hh
    have hx := (Finset.mem_filter.mp hh).2
    rw [inner_v, Kr_zero_sum r a ha x h hx, mul_zero, sub_zero, Esyn_assertL_v x y h hx,
      smul_neg]
  rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, sub_neg_eq_add, Esyn_assertL, Esyn_apply a,
    map_sum]
  simp only [map_smul, assertP_completion, smul_add, Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    by_cases h1 : NotInDom f x
    · have h1' : f x = none := h1
      rw [if_pos h1]
      by_cases h2 : f.symm y = none
      · rw [if_pos h2, if_pos ⟨h1', h2⟩]
      · rw [if_neg h2, if_neg (fun h => h2 h.2)]
    · have h1' : ¬ f x = none := h1
      rw [if_neg h1, if_neg (fun h => h1' h.1), smul_zero]

end L46Aux


open L46Aux in
/-- Lemma 4.6, Exact synthesis (Carolan, Majenz, arXiv:2609.28469 (version of 2026-11-03, sha256 52ebc507…), p.13), eq. (17).

**Formalization Note.** "Nonexistent levels are omitted": the sum runs over `Finset.Icc (r - 1) (r + 1)`
with natural-number subtraction, so level `−1` is left out at `r = 0`, and `E_{N+1} = 0` since
`ℐ_{N+1}` is empty. The point `x` is fixed but arbitrary (§4.2). -/
theorem solution {N r : ℕ} (x y : Fin N) {a : Hil (PartialPerm N)} (ha : a ∈ Kr N r) :
    ∑ j ∈ Finset.Icc (r - 1) (r + 1), synth N j (Lproj N j (compM x y a)) =
      assertP x y (synth N r a) := by
  have haL : a ∈ Lsub N r := by
    rw [eq_sum_ket a]
    apply Submodule.sum_mem
    intro f _
    by_cases hf : size f = r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, hf, rfl⟩)
    · rw [Kr_support r a ha f hf, zero_smul]; exact Submodule.zero_mem _
  have hband := (CompPermOracle.lemma_4_5 (N := N)).2.1 x y r a haL
  set v := compM x y a with hv
  have hsupp : ∀ f, size f ∉ Finset.Icc (r - 1) (r + 1) → v f = 0 := by
    intro f hf
    obtain ⟨v12, hv12, v3, hv3, hsum⟩ := Submodule.mem_sup.mp hband
    obtain ⟨v1, hv1, v2, hv2, hsum12⟩ := Submodule.mem_sup.mp hv12
    rw [← hsum, ← hsum12]
    simp only [Finset.mem_Icc, not_and_or, not_le] at hf
    have h2 : v2 f = 0 := support_zero (fun g => size g = r) v2 hv2 f (by omega)
    have h3 : v3 f = 0 := support_zero (fun g => size g = r + 1) v3 hv3 f (by omega)
    have h1 : v1 f = 0 := by
      rcases r with _ | t
      · simp only [LsubBelow, Submodule.mem_bot] at hv1
        rw [hv1]; rfl
      · exact support_zero (fun g => size g = t) v1 hv1 f (by omega)
    simp [h1, h2, h3]
  have hL : ∑ j ∈ Finset.Icc (r - 1) (r + 1), synth N j (Lproj N j v) = Esyn v := by
    have e1 : ∀ j, synth N j (Lproj N j v) = ∑ f ∈ levelSet N j, v f • completion f := by
      intro j
      rw [Lproj, ContinuousLinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro f hf
      rw [ketBra_apply, inner_ket_left, map_smul, synth_ket, if_pos (Finset.mem_filter.mp hf).2]
    simp only [e1]
    rw [Esyn_apply, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun f => size f ∈ Finset.Icc (r - 1) (r + 1))]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun f => ¬ size f ∈ Finset.Icc (r - 1) (r + 1)))
      (fun f hf => by rw [hsupp f (Finset.mem_filter.mp hf).2, zero_smul]), add_zero]
    rw [← Finset.sum_fiberwise_of_maps_to (g := size) (t := Finset.Icc (r - 1) (r + 1))
      (fun f hf => (Finset.mem_filter.mp hf).2)]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr
    · ext f
      simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hf; exact ⟨hf ▸ hj, hf⟩
      · intro hf; exact hf.2
    · intro f _; rfl
  have hR : synth N r a = Esyn a := by
    rw [Esyn_apply, synth, ContinuousLinearMap.sum_apply]
    simp only [ketBra_apply, inner_ket_left]
    rw [levelSet, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs with hf
    · rfl
    · rw [Kr_support r a ha f hf, zero_smul]
  rw [hL, hR, hv, Esyn_compM x y r a ha]
