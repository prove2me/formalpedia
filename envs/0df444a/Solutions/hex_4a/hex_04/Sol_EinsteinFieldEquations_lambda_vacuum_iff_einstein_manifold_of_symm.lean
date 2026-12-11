-- Prove2me | solution 1 for EinsteinFieldEquations.lambda_vacuum_iff_einstein_manifold_of_symm
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-11T16:23:53.423688+00:00
-- url     : https://prove2.me/submissions/1d20a3ff-d020-4509-b257-cd80e6373a11

import Definitions.hex_d1.hex_67.Def_efe_geometry

namespace LAMAux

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

end LAMAux

open EinsteinFieldEquations

theorem solution (g : Tensor2Field) (Lam kappa : ℝ) (x : Coord)
    (hg : IsUnit (g x).det) (hsymm : (g x).IsSymm) :
    SatisfiesEFE g Lam kappa (fun _ => 0) x ↔
      ∀ a b : Fin 4, ricci g a b x = Lam * (g x) a b := by
  have htr0 : metricTrace g (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x = 0 := by
    unfold metricTrace; simp
  constructor
  · intro h a b
    have hR : scalarCurvature g x = 4 * Lam := by
      have hz : (∑ a, ∑ b, (g x)⁻¹ a b *
          (1 * ricci g a b x + (Lam - (1/2:ℝ) * scalarCurvature g x) * (g x) a b
            + (-(0:ℝ)) * (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x a b)) = 0 := by
        refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
        have hab := h a b
        simp only [einsteinTensor] at hab
        have : (1 * ricci g a b x + (Lam - (1/2:ℝ) * scalarCurvature g x) * (g x) a b
            + (-(0:ℝ)) * (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x a b) = 0 := by
          simp only [Matrix.zero_apply] at hab ⊢
          linear_combination hab
        rw [this, mul_zero]
      rw [LAMAux.contract g (fun _ => 0) x hg hsymm 1 (Lam - (1/2:ℝ) * scalarCurvature g x) (-(0:ℝ))] at hz
      rw [htr0] at hz; linarith [hz]
    have hab := h a b
    simp only [einsteinTensor] at hab
    rw [hR] at hab
    simp only [Matrix.zero_apply] at hab
    linarith [hab]
  · intro h a b
    have hR : scalarCurvature g x = 4 * Lam := by
      have hz : (∑ a, ∑ b, (g x)⁻¹ a b *
          (1 * ricci g a b x + (-Lam) * (g x) a b + (-(0:ℝ)) * (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x a b)) = 0 := by
        refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
        have : (1 * ricci g a b x + (-Lam) * (g x) a b + (-(0:ℝ)) * (fun _ => (0 : Matrix (Fin 4) (Fin 4) ℝ)) x a b) = 0 := by
          rw [h a b]; ring
        rw [this, mul_zero]
      rw [LAMAux.contract g (fun _ => 0) x hg hsymm 1 (-Lam) (-(0:ℝ))] at hz
      rw [htr0] at hz; linarith [hz]
    simp only [einsteinTensor]
    rw [h a b, hR]
    simp only [Matrix.zero_apply, mul_zero]
    ring
