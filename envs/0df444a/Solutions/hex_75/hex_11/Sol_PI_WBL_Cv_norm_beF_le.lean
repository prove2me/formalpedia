-- Prove2me | solution 1 for PI.WBL.Cv.norm_beF_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:51:26.56702+00:00
-- url     : https://prove2.me/submissions/6745f6d9-e03c-497b-a1bd-42485c593bbf

import Definitions.hex_c9.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_PartAIff
import Definitions.hex_a1.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_OpNormLeOneOfIso
import Theorems.hex_d9.hex_fe.Thm_PI_WBL_Cv_opNorm_le_one_of_iso
import Theorems.hex_93.hex_6a.Thm_PI_WBL_Cv_norm_psi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
open scoped InnerProductSpace
noncomputable section
open PI PI.WBL PI.WBL.Cv
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.Cv
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (c : ℂ) (π : Mx k r → (Wp →L[ℂ] Wp))
    (σ : Mx k r → (H →L[ℂ] H)) (w v : H) (hG : GrpF k r z) (hπ : PiU z π) (p : Mt k r × Mt k r)
    (hp : Matrix.of p.1 ∈ UWset k r z) :
    ‖beF z c π σ w v p‖ ≤ ‖⟪v, σ (Matrix.of p.1 * Matrix.of p.2) w⟫_ℂ‖ := by
  have hinv : (Matrix.of p.1)⁻¹ ∈ UWset k r z := hG.2.2.1 _ hp
  have hπn : ‖π (Matrix.of p.1)⁻¹‖ ≤ 1 := opNorm_le_one_of_iso _ (hπ.2.2 _ hinv)
  unfold beF
  rw [norm_smul, norm_mul, norm_star, norm_psi, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) hπn
end PI.WBL.Cv
