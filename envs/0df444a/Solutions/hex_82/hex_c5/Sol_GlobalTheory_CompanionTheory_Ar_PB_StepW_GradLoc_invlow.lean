-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.invlow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:33:30.413043+00:00
-- url     : https://prove2.me/submissions/9a30c45b-e458-41b1-9741-f86c4daaaa0d

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_88.hex_1c.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GradLoc_star_dot_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution (N : ℕ) (A T : Matrix (Fin N) (Fin N) ℂ) (b : ℝ) (hb : 0 ≤ b) (hTA : T * A = 1)
    (hT : ∀ p q, ‖T p q‖ ≤ b) :
    (Aᴴ * A - ((((N : ℝ) ^ 2 * b ^ 2 + 1)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ((N : ℝ) ^ 2 * b ^ 2 + 1)⁻¹ := ⟨_, rfl⟩
  rw [← ha]
  have hD : 0 < (N : ℝ) ^ 2 * b ^ 2 + 1 := by positivity
  have ha0 : 0 < a := ha ▸ inv_pos.2 hD
  have hone : (((a : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by exact_mod_cast ha0.le)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_conjTranspose_mul_self A).sub hone.1) fun x => ?_
  obtain ⟨w, hw⟩ : ∃ w, w = A *ᵥ x := ⟨_, rfl⟩
  have hx : x = T *ᵥ w := by rw [hw, Matrix.mulVec_mulVec, hTA, Matrix.one_mulVec]
  have e : star x ⬝ᵥ ((Aᴴ * A - ((a : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) *ᵥ x) =
      star w ⬝ᵥ w - ((a : ℝ) : ℂ) * (star x ⬝ᵥ x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, ← hw, Matrix.dotProduct_mulVec, hw, Matrix.star_mulVec, smul_eq_mul]
  rw [e, star_dot_self, star_dot_self]
  have hle : ∑ i, ‖x i‖ ^ 2 ≤ (N : ℝ) ^ 2 * b ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
    have h1 : ∀ i, ‖x i‖ ^ 2 ≤ (N : ℝ) * b ^ 2 * ∑ c, ‖w c‖ ^ 2 := fun i => by
      have h2 : ‖x i‖ ≤ b * ∑ c, ‖w c‖ := by
        rw [hx, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hT _ _) (norm_nonneg _)
      have h3 : (∑ c, ‖w c‖) ^ 2 ≤ (N : ℝ) * ∑ c, ‖w c‖ ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun c => ‖w c‖)
        simpa using this
      calc ‖x i‖ ^ 2 ≤ (b * ∑ c, ‖w c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = b ^ 2 * (∑ c, ‖w c‖) ^ 2 := by ring
        _ ≤ b ^ 2 * ((N : ℝ) * ∑ c, ‖w c‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    calc ∑ i, ‖x i‖ ^ 2 ≤ ∑ _i : Fin N, (N : ℝ) * b ^ 2 * ∑ c, ‖w c‖ ^ 2 := Finset.sum_le_sum fun i _ => h1 i
      _ = _ := by simp; ring
  have hW : 0 ≤ ∑ i, ‖w i‖ ^ 2 := by positivity
  have hfin : a * ∑ i, ‖x i‖ ^ 2 ≤ ∑ i, ‖w i‖ ^ 2 := by
    have h4 : ∑ i, ‖x i‖ ^ 2 ≤ ((N : ℝ) ^ 2 * b ^ 2 + 1) * ∑ i, ‖w i‖ ^ 2 := by nlinarith
    calc a * ∑ i, ‖x i‖ ^ 2 ≤ a * (((N : ℝ) ^ 2 * b ^ 2 + 1) * ∑ i, ‖w i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h4 ha0.le
      _ = _ := by rw [ha, ← mul_assoc, inv_mul_cancel₀ hD.ne', one_mul]
  have : (0 : ℂ) ≤ (((∑ i, ‖w i‖ ^ 2) - a * ∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) :=
    Complex.zero_le_real.2 (by linarith)
  simpa using this
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
