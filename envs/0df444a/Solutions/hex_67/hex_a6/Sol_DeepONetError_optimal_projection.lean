-- Prove2me | solution 1 for DeepONetError.optimal_projection
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:24:29.579106+00:00
-- url     : https://prove2.me/submissions/65a30b28-b617-40bd-8725-c0d721fd22de

import Mathlib
import Definitions.hex_fb.hex_8e.Def_DeepONetError_Basic

open MeasureTheory

namespace DeepONetError

theorem _root_.solution {n p : ℕ} {U : Set (Fin n → ℝ)}
    [MeasurableSpace (L2 U)] [BorelSpace (L2 U)]
    (tau : Fin (p + 1) → L2 U) (htau : LinearIndependent ℝ (fun k : Fin p => tau k.succ))
    (nu : Measure (L2 U)) (hnu : IsP2 nu) :
    (∀ k, dualBasis (fun j => tau j.succ) k ∈
      Submodule.span ℝ (Set.range fun j : Fin p => tau j.succ)) ∧
    (∀ k l : Fin p, inner ℝ (tau l.succ) (dualBasis (fun j => tau j.succ) k) =
      if l = k then 1 else 0) ∧
    (∀ Proj : L2 U → EuclideanSpace ℝ (Fin p), Measurable Proj →
      recErr nu (trunkRec tau) (optProj tau) ≤ recErr nu (trunkRec tau) Proj) ∧
    (∀ u : L2 U, trunkRec tau (optProj tau u) =
      (tau 0 - ∑ k, inner ℝ (tau 0) (dualBasis (fun j => tau j.succ) k) • tau k.succ) +
        ∑ k, inner ℝ u (dualBasis (fun j => tau j.succ) k) • tau k.succ) ∧
    (tau 0 - ∑ k, inner ℝ (tau 0) (dualBasis (fun j => tau j.succ) k) • tau k.succ ∈
        (Submodule.span ℝ (Set.range fun j : Fin p => tau j.succ))ᗮ ∧
      ∑ k, inner ℝ (tau 0) (dualBasis (fun j => tau j.succ) k) • tau k.succ ∈
        Submodule.span ℝ (Set.range fun j : Fin p => tau j.succ)) := by
  let v : Fin p → L2 U := fun j => tau j.succ
  have h_mem_span : ∀ f : Fin p → ℝ, ∑ j, f j • v j ∈ Submodule.span ℝ (Set.range v) := by
    intro f
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have h_inner_sum : ∀ c : Fin p → ℝ,
      inner ℝ (∑ i, c i • v i) (∑ j, c j • v j) = ∑ i, c i * (gram v).mulVec c i := by
    intro c
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, inner_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, mul_comm]
    rfl
  have h_inj : Function.Injective (gram v).mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    have h0 : inner ℝ (∑ i, c i • v i) (∑ j, c j • v j) = 0 := by
      rw [h_inner_sum c]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hci : (gram v).mulVec c i = 0 := congr_fun hc i
      rw [hci, mul_zero]
    rw [inner_self_eq_zero] at h0
    exact funext (Fintype.linearIndependent_iff.mp htau c h0)
  have h_surj : Function.Surjective (gram v).mulVecLin :=
    LinearMap.injective_iff_surjective.mp h_inj
  have hdet : IsUnit (gram v).det := by
    let N : Matrix (Fin p) (Fin p) ℝ := fun j k =>
      Classical.choose (h_surj (fun i => (1 : Matrix (Fin p) (Fin p) ℝ) i k)) j
    have hMN : gram v * N = 1 := by
      ext i k
      change (gram v).mulVecLin
        (Classical.choose (h_surj (fun i => (1 : Matrix (Fin p) (Fin p) ℝ) i k))) i = _
      exact congr_fun
        (Classical.choose_spec (h_surj (fun i => (1 : Matrix (Fin p) (Fin p) ℝ) i k))) i
    apply isUnit_iff_ne_zero.mpr
    intro hzero
    have h := congrArg Matrix.det hMN
    simpa [Matrix.det_mul, hzero] using h
  have h_biorth : ∀ k l : Fin p, inner ℝ (v l) (dualBasis v k) = if l = k then 1 else 0 := by
    intro k l
    rw [dualBasis, inner_sum]
    have h1 : (∑ j, inner ℝ (v l) ((gram v)⁻¹ k j • v j)) = ((gram v)⁻¹ * gram v) k l := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_right, real_inner_comm (v j) (v l)]
      rfl
    rw [h1, Matrix.nonsing_inv_mul _ hdet, Matrix.one_apply]
    by_cases h : l = k <;> simp [h, Ne.symm]
  have h_v_eq : ∀ l : Fin p, v l = ∑ m, gram v l m • dualBasis v m := by
    intro l
    simp only [dualBasis, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h2 : ∀ j : Fin p, (∑ m, (gram v l m * (gram v)⁻¹ m j) • v j) =
        ((gram v * (gram v)⁻¹) l j) • v j := by
      intro j
      rw [← Finset.sum_smul, Matrix.mul_apply]
    simp_rw [h2, Matrix.mul_nonsing_inv _ hdet, Matrix.one_apply, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have h_orth_dual : ∀ (x : L2 U) (m : Fin p),
      inner ℝ (x - ∑ k, inner ℝ x (dualBasis v k) • v k) (dualBasis v m) = 0 := by
    intro x m
    rw [inner_sub_left, sum_inner]
    simp only [real_inner_smul_left, h_biorth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  have h_orth_v : ∀ (x : L2 U) (l : Fin p),
      inner ℝ (x - ∑ k, inner ℝ x (dualBasis v k) • v k) (v l) = 0 := by
    intro x l
    rw [h_v_eq l, inner_sum]
    exact Finset.sum_eq_zero fun m _ => by
      rw [real_inner_smul_right, h_orth_dual, mul_zero]
  have h_pointwise : ∀ (u : L2 U) (a : EuclideanSpace ℝ (Fin p)),
      ‖trunkRec tau (optProj tau u) - u‖ ≤ ‖trunkRec tau a - u‖ := by
    intro u a
    let r : L2 U := trunkRec tau (optProj tau u) - u
    let d : L2 U := ∑ l : Fin p, (a l - optProj tau u l) • v l
    have hrd : trunkRec tau a - u = r + d := by
      simp only [r, d, trunkRec, sub_smul, Finset.sum_sub_distrib]
      abel
    have hr_eq : r = -((u - tau 0) - ∑ k, inner ℝ (u - tau 0) (dualBasis v k) • v k) := by
      simp only [r, trunkRec, optProj, v]
      abel
    have hr_orth : inner ℝ r d = 0 := by
      rw [hr_eq, inner_neg_left, neg_eq_zero, inner_sum]
      exact Finset.sum_eq_zero fun l _ => by
        rw [real_inner_smul_right, h_orth_v (u - tau 0) l, mul_zero]
    have hsq : ‖trunkRec tau a - u‖ ^ 2 = ‖r‖ ^ 2 + ‖d‖ ^ 2 := by
      rw [hrd, norm_add_sq_real, hr_orth, mul_zero, add_zero]
    have hd : 0 ≤ ‖d‖ ^ 2 := sq_nonneg ‖d‖
    have hr0 : 0 ≤ ‖r‖ := norm_nonneg r
    have ha0 : 0 ≤ ‖trunkRec tau a - u‖ := norm_nonneg (trunkRec tau a - u)
    by_contra! hlt
    nlinarith
  refine ⟨fun k => h_mem_span ((gram v)⁻¹ k), h_biorth, ?_, ?_, ?_,
    h_mem_span (fun k => inner ℝ (tau 0) (dualBasis v k))⟩
  · intro Proj _
    refine ENNReal.rpow_le_rpow (lintegral_mono fun u => ?_) (by positivity)
    exact pow_le_pow_left' (ENNReal.coe_le_coe.mpr (h_pointwise u (Proj u))) 2
  · intro u
    simp only [trunkRec, optProj, v, inner_sub_left, sub_smul, Finset.sum_sub_distrib]
    abel
  · let w : L2 U := tau 0 - ∑ k, inner ℝ (tau 0) (dualBasis v k) • v k
    let P : Submodule ℝ (L2 U) :=
      { carrier := {u | inner ℝ u w = 0}
        zero_mem' := inner_zero_left w
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq] at ha hb ⊢
          rw [inner_add_left, ha, hb, add_zero]
        smul_mem' := fun c {a} ha => by
          simp only [Set.mem_setOf_eq] at ha ⊢
          rw [real_inner_smul_left, ha, mul_zero] }
    have h_le : Submodule.span ℝ (Set.range v) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      change inner ℝ (v l) w = 0
      rw [real_inner_comm]
      exact h_orth_v (tau 0) l
    intro u hu
    exact h_le hu

end DeepONetError
