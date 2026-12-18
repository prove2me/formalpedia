-- Prove2me | solution 1 for SubsysComplexity.Moments.eq_C38
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:51:26.232191+00:00
-- url     : https://prove2.me/submissions/c4d0b1ab-2079-4fa4-9805-4a3269d936ec

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
import Theorems.hex_cb.hex_00.Thm_IncoherentPurity_Adaptive_haar_moments

noncomputable section
open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped Matrix ComplexOrder Kronecker

namespace W36

variable {ι : Type} [Fintype ι] [DecidableEq ι]

instance haarU_isHaar : (haarU ι).IsHaarMeasure := by unfold haarU; infer_instance

lemma haarU_map_mul_right (g : Matrix.unitaryGroup ι ℂ) : (haarU ι).map (· * g) = haarU ι := by
  have : IsProbabilityMeasure ((haarU ι).map (· * g)) :=
    Measure.isProbabilityMeasure_map (continuous_mul_const g).measurable.aemeasurable
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

lemma integral_mul_right_haarU {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup ι ℂ → E) (g : Matrix.unitaryGroup ι ℂ) :
    ∫ V, f (V * g) ∂haarU ι = ∫ V, f V ∂haarU ι := by
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight g) (haarU ι) (haarU ι) :=
    ⟨(MeasurableEquiv.mulRight g).measurable, haarU_map_mul_right g⟩
  exact hmp.integral_comp' f

lemma integral_mul_left_haarU {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Matrix.unitaryGroup ι ℂ → E) (g : Matrix.unitaryGroup ι ℂ) :
    ∫ V, f (g * V) ∂haarU ι = ∫ V, f V ∂haarU ι :=
  integral_mul_left_eq_self f g

lemma exists_unitary_col (u : ι → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1) (i0 : ι) :
    ∃ W : Matrix ι ι ℂ, W ∈ Matrix.unitaryGroup ι ℂ ∧ W.mulVec (Pi.single i0 1) = u := by
  classical
  let v : ι → EuclideanSpace ℂ ι := fun _ => WithLp.toLp 2 u
  have hv : Orthonormal ℂ (({i0} : Set ι).restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    simp only [hij, if_true]
    have hn : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ ι)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [hu]
    change inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ ι) (WithLp.toLp 2 u) = 1
    rw [inner_self_eq_norm_sq_to_K, hn]; simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨(EuclideanSpace.basisFun ι ℂ).toBasis.toMatrix b,
    (EuclideanSpace.basisFun ι ℂ).toMatrix_orthonormalBasis_mem_unitary b, ?_⟩
  rw [Matrix.mulVec_single_one]
  ext y
  simp [Matrix.col, Module.Basis.toMatrix_apply, hb i0 rfl, v]

lemma reindex_mem {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (e : κ ≃ τ) (V : Matrix.unitaryGroup κ ℂ) :
    Matrix.reindex e e V.val ∈ Matrix.unitaryGroup τ ℂ := by
  have h := Matrix.mem_unitaryGroup_iff'.mp V.2
  rw [Matrix.mem_unitaryGroup_iff', Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, h,
    Matrix.submatrix_one_equiv]

/-- Reindexing the basis by `e : κ ≃ τ`, as a group homomorphism of unitary groups. -/
def reU {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (e : κ ≃ τ) : Matrix.unitaryGroup κ ℂ →* Matrix.unitaryGroup τ ℂ where
  toFun V := ⟨Matrix.reindex e e V.val, reindex_mem e V⟩
  map_one' := by
    apply Subtype.ext
    simp [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  map_mul' V W := by
    apply Subtype.ext
    simp only [Matrix.reindex_apply, Submonoid.coe_mul, Matrix.submatrix_mul_equiv]

lemma reU_val {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (e : κ ≃ τ) (V : Matrix.unitaryGroup κ ℂ) (i j : τ) :
    (reU e V).val i j = V.val (e.symm i) (e.symm j) := rfl

lemma continuous_reU {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (e : κ ≃ τ) : Continuous (reU e) := by
  refine Continuous.subtype_mk ?_ _
  show Continuous (fun V : Matrix.unitaryGroup κ ℂ =>
    (fun i j => V.val (e.symm i) (e.symm j) : Matrix τ τ ℂ))
  refine continuous_pi fun i => continuous_pi fun j => ?_
  exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

lemma reU_surj {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    (e : κ ≃ τ) (U : Matrix.unitaryGroup τ ℂ) :
    reU e (reU e.symm U) = U := by
  apply Subtype.ext
  funext i j
  simp [reU_val]

/-- A Haar basis (in the sense of `IncoherentPurity.Adaptive.HaarBasis`) obtained by pushing the
Haar measure of `U(ι)` forward along a reindexing of the basis. -/
def HBof {d : ℕ} (e : ι ≃ Fin d) : IncoherentPurity.Adaptive.HaarBasis d := by
  letI : MeasurableSpace (IncoherentPurity.Adaptive.Unitary d) := Subtype.instMeasurableSpace
  have hmeas : Measurable (reU e) := (continuous_reU e).measurable
  refine ⟨(haarU ι).map (reU e), Measure.isProbabilityMeasure_map hmeas.aemeasurable, ?_⟩
  intro U
  have hU : Measurable (fun V : IncoherentPurity.Adaptive.Unitary d => U * V) :=
    (continuous_const_mul U).measurable
  rw [Measure.map_map hU hmeas]
  have hU' : Measurable (fun V : Matrix.unitaryGroup ι ℂ => reU e.symm U * V) :=
    (continuous_const_mul _).measurable
  have hcomp : ((fun V : IncoherentPurity.Adaptive.Unitary d => U * V) ∘ reU e) =
      (reU e) ∘ (fun V : Matrix.unitaryGroup ι ℂ => reU e.symm U * V) := by
    funext V
    simp only [Function.comp, map_mul, reU_surj]
  rw [hcomp, ← Measure.map_map hmeas hU', map_mul_left_eq_self]

open IncoherentPurity.Adaptive in
lemma integral_pureHaar_HBof {d : ℕ} (hd : 0 < d) (e : ι ≃ Fin d) (F : (Fin d → ℂ) → ℂ)
    (hF : Continuous F) :
    ∫ v, F v ∂pureHaar (HBof e) = ∫ V, F (fun i => (reU e V).val i ⟨0, hd⟩) ∂haarU ι := by
  letI : MeasurableSpace (Unitary d) := Subtype.instMeasurableSpace
  have hmeas : Measurable (reU e) := (continuous_reU e).measurable
  have hcol : Continuous (fun U : Unitary d => fun i => U.val i ⟨0, hd⟩) :=
    continuous_pi fun i => (continuous_apply _).comp ((continuous_apply i).comp continuous_subtype_val)
  simp only [pureHaar, dif_pos hd]
  show ∫ v, F v ∂((haarU ι).map (reU e)).map (fun U : Unitary d => fun i => U.val i ⟨0, hd⟩) = _
  rw [integral_map hcol.measurable.aemeasurable hF.aestronglyMeasurable]
  exact integral_map hmeas.aemeasurable (hF.comp hcol).aestronglyMeasurable

/-- Tensor moments of a Haar-random state `V u` (`V` Haar on `U(ι)`, `u` a unit vector). -/
theorem haarU_col_moments (u : ι → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1) (j : ℕ) (x y : Fin j → ι) :
    ∫ V, ∏ a, (V.val *ᵥ u) (x a) * star ((V.val *ᵥ u) (y a)) ∂haarU ι =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin j) => ∀ a, x a = y (π a)).card : ℂ) /
        ∏ i : Fin j, ((Fintype.card ι : ℂ) + (i : ℕ)) := by
  classical
  have hne : Nonempty ι := by
    by_contra h; rw [not_nonempty_iff] at h; simp at hu
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let i0 : ι := e.symm ⟨0, hd⟩
  obtain ⟨W, hW, hWu⟩ := exists_unitary_col u hu i0
  let W' : Matrix.unitaryGroup ι ℂ := ⟨W, hW⟩
  let F : (Fin (Fintype.card ι) → ℂ) → ℂ := fun v => ∏ a, v (e (x a)) * star (v (e (y a)))
  have hF : Continuous F :=
    continuous_finsetProd _ fun a _ => (continuous_apply _).mul ((continuous_apply _).star)
  have h1 : ∀ V : Matrix.unitaryGroup ι ℂ,
      (∏ a, (V.val *ᵥ u) (x a) * star ((V.val *ᵥ u) (y a))) =
        F (fun i => (reU e (V * W')).val i ⟨0, hd⟩) := by
    intro V
    have hcol : ∀ p : ι, (V.val *ᵥ u) p = (reU e (V * W')).val (e p) ⟨0, hd⟩ := by
      intro p
      rw [reU_val, ← hWu, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
      simp [W', i0]
    simp only [F, hcol]
  simp_rw [h1]
  rw [integral_mul_right_haarU (fun V => F (fun i => (reU e V).val i ⟨0, hd⟩)) W']
  rw [← integral_pureHaar_HBof hd e F hF]
  have hm := congrFun (congrFun (IncoherentPurity.Adaptive.haar_moments hd (HBof e) j).2
    (e ∘ x)) (e ∘ y)
  simp only [Matrix.of_apply] at hm
  have hL : ∫ v, F v ∂IncoherentPurity.Adaptive.pureHaar (HBof e) =
      ∫ v, IncoherentPurity.Adaptive.tensorPower (IncoherentPurity.Adaptive.outer v) j (e ∘ x)
        (e ∘ y) ∂IncoherentPurity.Adaptive.pureHaar (HBof e) := rfl
  rw [hL, hm]
  simp only [Matrix.smul_apply, Matrix.sum_apply, IncoherentPurity.Adaptive.permutationOp]
  rw [Finset.sum_boole]
  have hcnt : (Finset.univ.filter fun π : Equiv.Perm (Fin j) =>
      e ∘ x = (e ∘ y) ∘ ⇑π.symm).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin j) => ∀ a, x a = y (π a)).card := by
    refine Finset.card_bij' (fun π _ => π.symm) (fun π _ => π.symm) ?_ ?_ ?_ ?_
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      intro a
      have := congrFun hπ a
      simpa using this
    · intro π hπ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      funext a
      simp [hπ a]
    · intro π _; simp
    · intro π _; simp
  rw [hcnt, Complex.real_smul]
  push_cast
  ring

end W36

namespace W36
open Equiv Finset

section Orbit
variable {k : ℕ}

lemma invariant_pow {α : Type} {π : Perm (Fin k)} {P : Fin k → α}
    (hP : P ∘ π = P) (n : ℕ) (x : Fin k) : P ((π ^ n) x) = P x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, ih]
    exact congrFun hP x

lemma constant_cycle {α : Type} {π : Perm (Fin k)} {P : Fin k → α}
    (hP : P ∘ π = P) {x y : Fin k} (h : π.SameCycle x y) : P x = P y := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  rw [← hn]
  exact (invariant_pow hP n x).symm

/-- Labels of the cycles of `π`, fixed points included. -/
abbrev Labels (π : Perm (Fin k)) := Function.fixedPoints π ⊕ π.cycleFactorsFinset

/-- The cycle of `π` through `x`. -/
def label (π : Perm (Fin k)) (x : Fin k) : Labels π := by
  classical
  exact if hx : π x = x then Sum.inl ⟨x, hx⟩
    else Sum.inr ⟨π.cycleOf x, π.cycleOf_mem_cycleFactorsFinset_iff.mpr
      (Perm.mem_support.mpr hx)⟩

lemma label_surjective (π : Perm (Fin k)) : Function.Surjective (label π) := by
  classical
  intro c
  cases c with
  | inl x =>
    refine ⟨x.val, ?_⟩
    have hx : π x.val = x.val := x.prop
    simp [label, hx]
  | inr c =>
    obtain ⟨x, hx⟩ := (Perm.mem_cycleFactorsFinset_iff.mp c.prop).1.nonempty_support
    have hn : π x ≠ x :=
      Perm.mem_support.mp (Perm.mem_cycleFactorsFinset_support_le c.prop hx)
    refine ⟨x, ?_⟩
    simp only [label, dif_neg hn]
    congr 1
    apply Subtype.ext
    exact (Perm.cycle_is_cycleOf hx c.prop).symm

lemma label_cycle (π : Perm (Fin k)) {x y : Fin k}
    (h : label π x = label π y) : π.SameCycle x y := by
  classical
  by_cases hx : π x = x <;> by_cases hy : π y = y
  · have he : x = y := by simpa [label, hx, hy, Subtype.ext_iff] using h
    exact he ▸ Perm.SameCycle.refl π x
  · simp [label, hx, hy] at h
  · simp [label, hx, hy] at h
  · have he : π.cycleOf x = π.cycleOf y := by
      simpa [label, hx, hy, Subtype.ext_iff] using h
    exact (Perm.sameCycle_iff_cycleOf_eq_of_mem_support
      (Perm.mem_support.mpr hx) (Perm.mem_support.mpr hy)).mpr he

lemma label_apply (π : Perm (Fin k)) (x : Fin k) :
    label π (π x) = label π x := by
  classical
  by_cases hx : π x = x
  · rw [hx]
  · have hy : π (π x) ≠ π x := fun h => hx (π.injective h)
    simp only [label, dif_neg hx, dif_neg hy]
    congr 1
    apply Subtype.ext
    exact (Perm.SameCycle.rfl.apply_left).cycleOf_eq

/-- Functions invariant under `π` are the functions of the cycles of `π`. -/
def fixedEquiv (π : Perm (Fin k)) (α : Type) :
    {P : Fin k → α // P ∘ π = P} ≃ (Labels π → α) := by
  classical
  let r := Function.surjInv (label_surjective π)
  have hr : ∀ c, label π (r c) = c := Function.surjInv_eq (label_surjective π)
  exact {
    toFun := fun P c => P.val (r c)
    invFun := fun f => ⟨fun x => f (label π x), by
      funext x
      exact congrArg f (label_apply π x)⟩
    left_inv := by
      intro P
      apply Subtype.ext
      funext x
      exact constant_cycle P.prop (label_cycle π (hr (label π x)))
    right_inv := by
      intro f
      funext c
      exact congrArg f (hr c) }

lemma fixedEquiv_symm_apply (π : Perm (Fin k)) (α : Type) (f : Labels π → α) (x : Fin k) :
    ((fixedEquiv π α).symm f).val x = f (label π x) := rfl

/-- Size of the fibre of `label` over a fixed point. -/
lemma card_label_inl (π : Perm (Fin k)) (x : Function.fixedPoints π) :
    (univ.filter fun t => label π t = Sum.inl x).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨x.val, ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    by_cases ht : π t = t
    · simp only [label, dif_pos ht, Sum.inl.injEq] at h
      exact congrArg Subtype.val h
    · simp [label, dif_neg ht] at h
  · intro h
    subst h
    have hx : π x.val = x.val := x.prop
    simp [label, hx]

/-- Size of the fibre of `label` over a cycle. -/
lemma card_label_inr (π : Perm (Fin k)) (c : π.cycleFactorsFinset) :
    (univ.filter fun t => label π t = Sum.inr c).card = (c.val.support).card := by
  classical
  congr 1
  ext t
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    by_cases ht : π t = t
    · simp [label, dif_pos ht] at h
    · simp only [label, dif_neg ht, Sum.inr.injEq] at h
      have hc : π.cycleOf t = c.val := congrArg Subtype.val h
      rw [← hc, Perm.mem_support_cycleOf_iff]
      exact ⟨Perm.SameCycle.refl _ _, Perm.mem_support.mpr ht⟩
  · intro h
    have ht : π t ≠ t := Perm.mem_support.mp (Perm.mem_cycleFactorsFinset_support_le c.prop h)
    simp only [label, dif_neg ht]
    congr 1
    apply Subtype.ext
    exact (Perm.cycle_is_cycleOf h c.prop).symm

/-- **Weighted count of `π`-invariant words.** For weights `w : α → R`,
`∑_{P ∘ π = P} ∏_t w (P t) = ∏_{m ∈ λ(π)} ∑_i w i ^ m`, the product over the cycle type of `π`
with fixed points included. -/
theorem orbit_sum {α : Type} [Fintype α] [DecidableEq α] {R : Type} [CommRing R]
    (π : Perm (Fin k)) (w : α → R) :
    ∑ P : Fin k → α, (if (∀ a, P a = P (π a)) then ∏ t, w (P t) else 0) =
      (π.partition.parts.map (fun m => ∑ i, w i ^ m)).prod := by
  classical
  -- Step 1: restrict to invariant words
  have h1 : ∑ P : Fin k → α, (if (∀ a, P a = P (π a)) then ∏ t, w (P t) else 0) =
      ∑ P : {P : Fin k → α // P ∘ π = P}, ∏ t, w (P.val t) := by
    rw [← Finset.sum_filter]
    have hfilt : (univ.filter fun P : Fin k → α => ∀ a, P a = P (π a)) =
        univ.filter fun P : Fin k → α => P ∘ π = P := by
      ext P
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro h; funext a; exact (h a).symm
      · intro h a; exact (congrFun h a).symm
    rw [hfilt]
    exact (Finset.sum_subtype _ (by simp) (fun P : Fin k → α => ∏ t, w (P t)))
  rw [h1]
  -- Step 2: transport to functions of the labels
  rw [← (fixedEquiv π α).symm.sum_comp]
  simp only [fixedEquiv_symm_apply]
  -- Step 3: group the product by labels
  have h3 : ∀ f : Labels π → α, ∏ t, w (f (label π t)) =
      ∏ ℓ : Labels π, w (f ℓ) ^ (univ.filter fun t => label π t = ℓ).card := by
    intro f
    rw [Finset.prod_comp (fun ℓ => w (f ℓ)) (label π)]
    have himg : (univ : Finset (Fin k)).image (label π) = univ := by
      ext ℓ
      simp only [mem_image, mem_univ, true_and, iff_true]
      exact label_surjective π ℓ
    rw [himg]
  simp only [h3]
  -- Step 4: sum of products = product of sums
  rw [← Fintype.prod_sum (fun ℓ i => w i ^ (univ.filter fun t => label π t = ℓ).card)]
  rw [Fintype.prod_sum_type]
  simp only [card_label_inl, card_label_inr, pow_one]
  rw [Finset.prod_const, Finset.card_univ, Perm.card_fixedPoints, Perm.sum_cycleType]
  -- Step 5: the right-hand side
  rw [Perm.parts_partition, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Perm.cycleType_def, Multiset.map_map, mul_comm]
  congr 1
  · rw [Finset.prod_coe_sort (s := π.cycleFactorsFinset)
      (f := fun c => ∑ i, w i ^ c.support.card)]
    rfl
  · simp [Fintype.card_fin]

end Orbit

end W36

namespace W36
open SubsysComplexity.Moments

section Overlap
variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

lemma conj_pureProj {ι : Type} [Fintype ι] (U : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι)
    (p q : ι) :
    (U * pureProj ψ * Uᴴ) p q =
      (U *ᵥ (fun i => ψ i)) p * star ((U *ᵥ (fun i => ψ i)) q) := by
  simp only [Matrix.mul_apply, pureProj, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, Finset.sum_mul, Finset.mul_sum, star_mul']
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [RCLike.star_def]
  ring

/-- The local unitary `W† ⊗ 1` that diagonalizes `σ ⊗ 1`. -/
def Mk (W : Matrix ιA ιA ℂ) : Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  (star W) ⊗ₖ (1 : Matrix ιB ιB ℂ)

lemma Mk_mem (W : Matrix ιA ιA ℂ) (hW : W ∈ Matrix.unitaryGroup ιA ℂ) :
    (Mk W : Matrix (ιA × ιB) (ιA × ιB) ℂ) ∈ Matrix.unitaryGroup (ιA × ιB) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  simp only [Mk, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
  rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [← Matrix.star_eq_conjTranspose] at *
  have h2 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  rw [h2, Matrix.one_kronecker_one]

lemma Mk_mulVec (W : Matrix ιA ιA ℂ) (φ : ιA × ιB → ℂ) (c : ιA) (b : ιB) :
    ((Mk W : Matrix (ιA × ιB) (ιA × ιB) ℂ) *ᵥ φ) (c, b) = ∑ a, star (W a c) * φ (a, b) := by
  simp only [Mk, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Matrix.star_apply, Matrix.one_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [mul_ite, ite_mul]

/-- The overlap `tr(ρσ)` of the reduced state of `U ψ` with a Hermitian `σ = W Λ W†`, in the
eigenbasis of `σ`: `tr(ρσ) = Σ_{(c,b)} λ_c |((W† ⊗ 1) U ψ)_{(c,b)}|²`. -/
theorem overlap_eq (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (ψ : EuclideanSpace ℂ (ιA × ιB))
    (σ : Matrix ιA ιA ℂ) (hσ : σ.IsHermitian) :
    overlap (reducedState U ψ) σ =
      ∑ p : ιA × ιB, hσ.eigenvalues p.1 *
        ‖(((Mk (hσ.eigenvectorUnitary : Matrix ιA ιA ℂ)) * U) *ᵥ (fun i => ψ i)) p‖ ^ 2 := by
  set W : Matrix ιA ιA ℂ := (↑hσ.eigenvectorUnitary : Matrix ιA ιA ℂ) with hW
  set φ : ιA × ιB → ℂ := U *ᵥ (fun i => ψ i) with hφ
  have hσW : ∀ a' a, σ a' a = ∑ c, W a' c * (hσ.eigenvalues c : ℂ) * star (W a c) := by
    intro a' a
    conv_lhs => rw [hσ.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply]
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Function.comp_apply, Matrix.star_apply, W]
    rfl
  have hρ : ∀ a a', reducedState U ψ a a' = ∑ b, φ (a, b) * star (φ (a', b)) := by
    intro a a'
    simp only [reducedState, ptraceB, conj_pureProj, φ]
  have hχ : ∀ p : ιA × ιB, ((Mk W * U) *ᵥ (fun i => ψ i)) p = ∑ a, star (W a p.1) * φ (a, p.2) := by
    intro p
    rw [← Matrix.mulVec_mulVec, Mk_mulVec]
  -- complex form of the right-hand side
  have hR : ((∑ p : ιA × ιB, hσ.eigenvalues p.1 *
        ‖((Mk W * U) *ᵥ (fun i => ψ i)) p‖ ^ 2 : ℝ) : ℂ) =
      ∑ c, ∑ b, ∑ a, ∑ a', (hσ.eigenvalues c : ℂ) * (star (W a c) * φ (a, b)) *
        (W a' c * star (φ (a', b))) := by
    push_cast
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hχ (c, b), ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    dsimp only
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp only [map_mul, Complex.conj_conj, RCLike.star_def]
    ring
  have hT : (reducedState U ψ * σ).trace =
      ((∑ p : ιA × ιB, hσ.eigenvalues p.1 *
        ‖((Mk W * U) *ᵥ (fun i => ψ i)) p‖ ^ 2 : ℝ) : ℂ) := by
    rw [hR]
    have hL : (reducedState U ψ * σ).trace =
        ∑ a, ∑ a', ∑ c, ∑ b, φ (a, b) * star (φ (a', b)) *
          (W a' c * (hσ.eigenvalues c : ℂ) * star (W a c)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hρ, hσW, Finset.sum_mul,
        Finset.mul_sum]
    rw [hL]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun a' _ => ?_
    ring
  simp only [overlap]
  rw [hT, Complex.ofReal_re]

end Overlap

end W36


namespace W36
open SubsysComplexity.Moments

section Moment
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma continuous_col_prod (u : ι → ℂ) {k : ℕ} (P : Fin k → ι) :
    Continuous (fun V : Matrix.unitaryGroup ι ℂ =>
      ∏ t, ((V.val *ᵥ u) (P t) * star ((V.val *ᵥ u) (P t)))) := by
  have hent : ∀ p j : ι, Continuous (fun V : Matrix.unitaryGroup ι ℂ => (V.val : Matrix ι ι ℂ) p j) := by
    intro p j
    exact (continuous_apply j).comp ((continuous_apply p).comp continuous_subtype_val)
  have hv : ∀ p : ι, Continuous (fun V : Matrix.unitaryGroup ι ℂ => (V.val *ᵥ u) p) := by
    intro p
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ => (hent p j).mul continuous_const
  exact continuous_finsetProd _ fun t _ => (hv (P t)).mul (hv (P t)).star

/-- The `k`-th Haar moment of the diagonal quadratic form `Σ_p c_p |(V u)_p|²`. -/
theorem moment_diag (u : ι → ℂ) (hu : ∑ y, ‖u y‖ ^ 2 = 1) (c : ι → ℂ) (k : ℕ) :
    ∫ V, (∑ p, c p * ((V.val *ᵥ u) p * star ((V.val *ᵥ u) p))) ^ k ∂haarU ι =
      (∑ π : Equiv.Perm (Fin k), (π.partition.parts.map (fun m => ∑ i, c i ^ m)).prod) /
        ∏ i : Fin k, ((Fintype.card ι : ℂ) + (i : ℕ)) := by
  classical
  have hexp : ∀ V : Matrix.unitaryGroup ι ℂ,
      (∑ p, c p * ((V.val *ᵥ u) p * star ((V.val *ᵥ u) p))) ^ k =
        ∑ P : Fin k → ι, (∏ t, c (P t)) *
          ∏ t, ((V.val *ᵥ u) (P t) * star ((V.val *ᵥ u) (P t))) := by
    intro V
    rw [Finset.sum_pow', Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, haarU_col_moments u hu k]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [← orbit_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    split_ifs <;> simp
  · intro P _
    exact ((continuous_col_prod u P).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end Moment

section Main
variable {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]

lemma trace_pow_eq (σ : Matrix ιA ιA ℂ) (hH : σ.IsHermitian) (m : ℕ) :
    (σ ^ m).trace = ∑ a, (hH.eigenvalues a : ℂ) ^ m := by
  set W : Matrix ιA ιA ℂ := (↑hH.eigenvectorUnitary : Matrix ιA ιA ℂ) with hW
  have hWW : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  set Dg : Matrix ιA ιA ℂ := diagonal (RCLike.ofReal ∘ hH.eigenvalues) with hDg
  have hσ : σ = W * Dg * star W := by
    conv_lhs => rw [hH.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, W, Dg]
  have hpow : ∀ n : ℕ, σ ^ n = W * Dg ^ n * star W := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      exact (Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2).symm
    | succ n ih =>
      rw [pow_succ, ih, hσ, pow_succ]
      calc W * Dg ^ n * star W * (W * Dg * star W)
          = W * Dg ^ n * (star W * W) * Dg * star W := by noncomm_ring
        _ = W * (Dg ^ n * Dg) * star W := by rw [hWW]; noncomm_ring
  rw [hpow, Matrix.trace_mul_cycle, hWW, Matrix.one_mul, hDg, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  rfl

lemma trace_pow_re (σ : Matrix ιA ιA ℂ) (hH : σ.IsHermitian) (m : ℕ) :
    (((σ ^ m).trace.re : ℝ) : ℂ) = ∑ a, (hH.eigenvalues a : ℂ) ^ m := by
  rw [trace_pow_eq σ hH m]
  have : (∑ a, (hH.eigenvalues a : ℂ) ^ m) = ((∑ a, hH.eigenvalues a ^ m : ℝ) : ℂ) := by
    push_cast; rfl
  rw [this, Complex.ofReal_re]

lemma prod_Icc_eq (N k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, ((N : ℝ) + k - i) = ∏ i : Fin k, ((N : ℝ) + (i : ℕ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (N : ℝ) + (i : ℕ)) k]
  refine Finset.prod_nbij' (fun i => k - i) (fun j => k - j) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    simp only [Finset.mem_range]
    omega
  · intro a ha
    simp only [Finset.mem_range] at ha
    simp only [Finset.mem_Icc]
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    show k - (k - a) = a
    omega
  · intro a ha
    simp only [Finset.mem_range] at ha
    show k - (k - a) = a
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    show (N : ℝ) + k - a = (N : ℝ) + ((k - a : ℕ) : ℝ)
    rw [Nat.cast_sub ha.2]
    ring

theorem main (k : ℕ) (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂(haarU (ιA × ιB)) =
      (∑ π : Equiv.Perm (Fin k),
          (Fintype.card ιB : ℝ) ^ numCycles π *
            ((cycleParts π).map (fun m => (σ ^ m).trace.re)).prod) /
        ∏ i ∈ Finset.Icc 1 k, ((Fintype.card ιA * Fintype.card ιB : ℕ) + k - i : ℝ) := by
  classical
  have hH : σ.IsHermitian := hσ.1.isHermitian
  set W : Matrix ιA ιA ℂ := (↑hH.eigenvectorUnitary : Matrix ιA ιA ℂ) with hW
  set u : ιA × ιB → ℂ := fun i => ψ i with hu_def
  have hu : ∑ y, ‖u y‖ ^ 2 = 1 := by
    have h := hψ
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
    exact h
  let M : Matrix.unitaryGroup (ιA × ιB) ℂ := ⟨Mk W, Mk_mem W hH.eigenvectorUnitary.2⟩
  let F : Matrix.unitaryGroup (ιA × ιB) ℂ → ℝ := fun V =>
    (∑ p : ιA × ιB, hH.eigenvalues p.1 * ‖(V.val *ᵥ u) p‖ ^ 2) ^ k
  have h1 : ∀ U : Matrix.unitaryGroup (ιA × ιB) ℂ,
      overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k = F (M * U) := by
    intro U
    rw [overlap_eq U.val ψ σ hH]
    rfl
  simp_rw [h1]
  rw [integral_mul_left_haarU F M]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h2 : ∀ V : Matrix.unitaryGroup (ιA × ιB) ℂ, ((F V : ℝ) : ℂ) =
      (∑ p : ιA × ιB, (hH.eigenvalues p.1 : ℂ) *
        ((V.val *ᵥ u) p * star ((V.val *ᵥ u) p))) ^ k := by
    intro V
    simp only [F]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [RCLike.star_def, Complex.mul_conj']
  simp_rw [h2]
  rw [moment_diag u hu (fun p : ιA × ιB => (hH.eigenvalues p.1 : ℂ)) k]
  -- the numerator
  have hnum : ∀ π : Equiv.Perm (Fin k),
      (π.partition.parts.map (fun m => ∑ p : ιA × ιB, (hH.eigenvalues p.1 : ℂ) ^ m)).prod =
        (((Fintype.card ιB : ℝ) ^ numCycles π *
          ((cycleParts π).map (fun m => (σ ^ m).trace.re)).prod : ℝ) : ℂ) := by
    intro π
    have hs : ∀ m : ℕ, (∑ p : ιA × ιB, (hH.eigenvalues p.1 : ℂ) ^ m) =
        (Fintype.card ιB : ℂ) * (((σ ^ m).trace.re : ℝ) : ℂ) := by
      intro m
      rw [trace_pow_re σ hH m, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.mul_sum]
    simp_rw [hs]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
    have hcast : (((Multiset.map (fun m => (σ ^ m).trace.re) π.partition.parts).prod : ℝ) : ℂ) =
        (Multiset.map (fun m => (((σ ^ m).trace.re : ℝ) : ℂ)) π.partition.parts).prod := by
      have := map_multiset_prod Complex.ofRealHom
        (Multiset.map (fun m => (σ ^ m).trace.re) π.partition.parts)
      simpa [Multiset.map_map, Function.comp_def] using this
    push_cast
    simp only [numCycles, cycleParts]
    rw [hcast]
  rw [Finset.sum_congr rfl fun π _ => hnum π]
  rw [prod_Icc_eq, Fintype.card_prod]
  push_cast
  rfl

end Main

end W36

open SubsysComplexity.Moments

theorem solution {ιA ιB : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    (k : ℕ) (ψ : EuclideanSpace ℂ (ιA × ιB)) (hψ : ‖ψ‖ = 1)
    (σ : Matrix ιA ιA ℂ) (hσ : IsDensity σ) :
    ∫ U, overlap (reducedState (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) ψ) σ ^ k ∂(haarU (ιA × ιB)) =
      (∑ π : Equiv.Perm (Fin k),
          (Fintype.card ιB : ℝ) ^ numCycles π *
            ((cycleParts π).map (fun m => (σ ^ m).trace.re)).prod) /
        ∏ i ∈ Finset.Icc 1 k, ((Fintype.card ιA * Fintype.card ιB : ℕ) + k - i : ℝ) :=
  W36.main k ψ hψ σ hσ
