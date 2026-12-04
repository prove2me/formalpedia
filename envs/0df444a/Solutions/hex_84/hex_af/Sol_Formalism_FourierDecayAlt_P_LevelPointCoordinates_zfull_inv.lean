-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.zfull_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:49:58.648314+00:00
-- url     : https://prove2.me/submissions/559a79c8-1d9a-493f-9a4e-90e3b987106b

import Definitions.hex_ce.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UpperMinorOfLevelPoint
import Definitions.hex_da.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointCornerScaledSingleComm
import Theorems.hex_3c.hex_ee.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_mul
import Theorems.hex_73.hex_a7.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_one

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
    (zfull Z τ)⁻¹ = zfull Z⁻¹ τ⁻¹ := by
  refine Matrix.inv_eq_left_inv ?_
  rw [zfull_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hZ), inv_mul_cancel₀ hτ, zfull_one]
end Formalism.FourierDecayAlt.P.LevelPointCoordinates
