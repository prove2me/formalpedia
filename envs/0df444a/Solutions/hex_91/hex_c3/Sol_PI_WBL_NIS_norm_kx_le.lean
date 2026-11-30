-- Prove2me | solution 1 for PI.WBL.NIS.norm_kx_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:57:06.801161+00:00
-- url     : https://prove2.me/submissions/13b8cd0b-8a88-4676-9ea0-c279b7f8b1c8

import Definitions.hex_08.hex_69.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSGInt
import Definitions.hex_da.hex_92.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_BesselUnitNorm_BesselNormSteps_BesselLine_FSWeil
import Definitions.hex_c3.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BesselDecayBounds_SchurDecayBounds_NormIdCore
import Theorems.hex_93.hex_6a.Thm_PI_WBL_Cv_norm_psi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.WBL PI.WBL.NIS
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions PI.BesselLine PI.WBL PI.WBL.FSW
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
namespace PI.WBL.NIS
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {c : ℂ} {π : Mx k r → (Wp →L[ℂ] Wp)} (hGr : Cv.GrpF k r z)
    (hPi : Cv.PiU z π) (ξ : Wp) {p : Mt k r × Mt k r} (hp : Matrix.of p.1 ∈ UWset k r z) :
    ‖kx z c π ξ p‖ ≤ ‖ξ‖ ^ 2 := by
  unfold kx
  rw [norm_mul, Cv.norm_psi, one_mul, norm_star]
  calc ‖⟪ξ, π (Matrix.of p.1)⁻¹ ξ⟫_ℂ‖ ≤ ‖ξ‖ * ‖π (Matrix.of p.1)⁻¹ ξ‖ := norm_inner_le_norm _ _
    _ = ‖ξ‖ ^ 2 := by rw [hPi.2.2 _ (hGr.2.2.1 _ hp)]; ring
end PI.WBL.NIS
