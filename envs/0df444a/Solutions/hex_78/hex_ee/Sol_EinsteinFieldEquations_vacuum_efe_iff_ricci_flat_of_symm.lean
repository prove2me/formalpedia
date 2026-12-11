-- Prove2me | solution 1 for EinsteinFieldEquations.vacuum_efe_iff_ricci_flat_of_symm
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-11T16:23:05.372431+00:00
-- url     : https://prove2.me/submissions/b71c789c-ad9d-445d-b1aa-defe658359a1

import Definitions.hex_d1.hex_67.Def_efe_geometry

namespace VACAux

open EinsteinFieldEquations

lemma metricTrace_g (g : Tensor2Field) (x : Coord) (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm) :
    metricTrace g g x = 4 := by
  unfold metricTrace
  have hinv := Matrix.nonsing_inv_mul (g x) hg
  calc ∑ a, ∑ b, (g x)⁻¹ a b * (g x) a b
      = ∑ a, ∑ b, (g x)⁻¹ a b * (g x) b a := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
        rw [hsymm.apply b a]
    _ = ∑ a, ((g x)⁻¹ * (g x)) a a := by
        refine Finset.sum_congr rfl (fun a _ => ?_); rw [Matrix.mul_apply]
    _ = ∑ a, (1 : Matrix (Fin 4) (Fin 4) ℝ) a a := by rw [hinv]
    _ = 4 := by simp [Matrix.one_apply_eq]

lemma scalar_eq (g : Tensor2Field) (x : Coord) :
    scalarCurvature g x = ∑ a, ∑ b, (g x)⁻¹ a b * ricci g a b x := by
  unfold scalarCurvature metricTrace
  simp [Matrix.of_apply]

lemma contract (g T : Tensor2Field) (x : Coord) (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm)
    (c1 c2 c3 : ℝ) :
    (∑ a, ∑ b, (g x)⁻¹ a b * (c1 * ricci g a b x + c2 * (g x) a b + c3 * T x a b))
    = c1 * scalarCurvature g x + c2 * 4 + c3 * metricTrace g T x := by
  have hgg := metricTrace_g g x hg hsymm
  rw [scalar_eq g x, ← hgg]
  show _ = c1 * (∑ a, ∑ b, (g x)⁻¹ a b * ricci g a b x)
    + c2 * metricTrace g g x + c3 * metricTrace g T x
  unfold metricTrace
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by ring))

end VACAux

open EinsteinFieldEquations

theorem solution (g : Tensor2Field) (kappa : ℝ) (x : Coord)
    (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm) :
    SatisfiesEFE g 0 kappa (fun _ => 0) x ↔ ∀ a b : Fin 4, ricci g a b x = 0 := by
  have htr0 : metricTrace g (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x = 0 := by
    unfold metricTrace; simp
  constructor
  · intro h a b
    have hR : scalarCurvature g x = 0 := by
      have hz : (∑ a, ∑ b, (g x)⁻¹ a b *
          (1 * ricci g a b x + (-(1/2:ℝ) * scalarCurvature g x) * (g x) a b
            + (-kappa) * (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x a b)) = 0 := by
        refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
        have hab := h a b
        simp only [einsteinTensor] at hab
        have : (1 * ricci g a b x + (-(1/2:ℝ) * scalarCurvature g x) * (g x) a b
            + (-kappa) * (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x a b) = 0 := by
          simp only [Matrix.zero_apply] at hab ⊢
          linear_combination hab
        rw [this, mul_zero]
      rw [VACAux.contract g (fun _ => 0) x hg hsymm 1 (-(1/2:ℝ) * scalarCurvature g x) (-kappa)] at hz
      rw [htr0] at hz; linarith [hz]
    have hab := h a b
    simp only [einsteinTensor] at hab
    rw [hR] at hab
    simp only [Matrix.zero_apply] at hab
    linarith [hab]
  · intro h a b
    have hR : scalarCurvature g x = 0 := by
      rw [VACAux.scalar_eq g x]
      refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
      rw [h a b, mul_zero]
    simp only [einsteinTensor]
    rw [h a b, hR]
    simp
