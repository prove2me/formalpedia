-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_gram_det_eq_of_span_eq_f139998770b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:50:48.640155+00:00
-- url     : https://prove2.me/submissions/0bae26fa-605d-4b3a-be28-fda150f5ca66

import Mathlib
import Definitions.hex_91.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_Statements
import Definitions.hex_58.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_IsOpenKappaOpenNeighbourhood
import Definitions.hex_92.hex_86.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_CovolumeLeadingEqGramCovolFirstBlock
import Theorems.hex_5a.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_MatrixChart_realIPForm_apply_86206b5f6152

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
open Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
theorem _root_.solution {g q k : ℕ} (Y : Matrix (Fin g) (Fin g) ℝ)
    (v : Fin k → Fin g → ℂ) (hv : LinearIndependent ℤ v) (b : Fin q → Fin g → ℂ)
    (hb : LinearIndependent ℤ b)
    (hspan : Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range v)) :
    (Matrix.of fun i j => realIP Y (b i) (b j)).det =
      (Matrix.of fun i j => realIP Y (v i) (v j)).det := by
  obtain rfl : q = k := by
    have h1 := finrank_span_eq_card hb
    rw [hspan, finrank_span_eq_card hv] at h1
    simpa using h1.symm
  have hc : ∀ i, ∃ c : Fin q → ℤ, ∑ j, c j • v j = b i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan ▸ Submodule.subset_span ⟨i, rfl⟩)
  have hd : ∀ j, ∃ d : Fin q → ℤ, ∑ i, d i • b i = v j := fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hspan.symm ▸ Submodule.subset_span ⟨j, rfl⟩)
  choose c hc using hc
  choose d hd using hd
  have hdc : Matrix.of d * Matrix.of c = 1 := by
    ext j l
    refine Fintype.linearIndependent_iffₛ.mp hv (fun l => (Matrix.of d * Matrix.of c) j l)
      (fun l => (1 : Matrix (Fin q) (Fin q) ℤ) j l) ?_ l
    calc ∑ l, (Matrix.of d * Matrix.of c) j l • v l = ∑ i, d j i • b i := by
          simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          simp only [← Finset.smul_sum, hc]
      _ = ∑ l, (1 : Matrix (Fin q) (Fin q) ℤ) j l • v l := by
          rw [hd j]
          simp [Matrix.one_apply]
  have hunit : IsUnit (Matrix.of c).det := by
    have := congrArg Matrix.det hdc
    rw [Matrix.det_mul, Matrix.det_one, mul_comm] at this
    exact IsUnit.of_mul_eq_one _ this
  have hsq : (((Matrix.of c).det : ℤ) : ℝ) ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [h]
  have hdet : ((Matrix.of c).map (Int.cast : ℤ → ℝ)).det = (((Matrix.of c).det : ℤ) : ℝ) :=
    ((Int.castRingHom ℝ).map_det _).symm
  have hG : (Matrix.of fun i j => realIP Y (b i) (b j)) =
      (Matrix.of c).map (Int.cast : ℤ → ℝ) * (Matrix.of fun i j => realIP Y (v i) (v j)) *
        ((Matrix.of c).map (Int.cast : ℤ → ℝ))ᵀ := by
    ext i l
    rw [Matrix.of_apply, ← hc i, ← hc l]
    show realIPForm Y (∑ j, c i j • v j) (∑ j, c l j • v j) = _
    simp only [map_sum, LinearMap.sum_apply]
    simp only [map_zsmul, LinearMap.smul_apply]
    simp only [zsmul_eq_mul, realIPForm_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.of_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
  linear_combination (Matrix.of fun i j => realIP Y (v i) (v j)).det * hsq
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.MatrixChart
