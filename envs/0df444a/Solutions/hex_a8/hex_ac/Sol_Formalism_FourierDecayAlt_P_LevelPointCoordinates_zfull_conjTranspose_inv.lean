-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_conjTranspose_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:07:21.689391+00:00
-- url     : https://prove2.me/submissions/b27c948d-5a82-4189-8e1f-b9950e5a8c41

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_cd.hex_82.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_conjTranspose
import Theorems.hex_84.hex_af.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_inv
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {j : ℕ}
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates
theorem _root_.solution {Z : Matrix (Fin j) (Fin j) ℂ} {τ : ℂ} (hZ : Z.det ≠ 0) (hτ : τ ≠ 0) :
    ((zfull Z τ)ᴴ)⁻¹ = zfull (Zᴴ)⁻¹ (star τ)⁻¹ := by
  rw [zfull_conjTranspose, zfull_inv (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hZ)
    (star_ne_zero.mpr hτ)]
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
