-- Prove2me | solution 1 for GlobalTheory.SgInf.IsomBound.det_isUnit_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:13:38.632216+00:00
-- url     : https://prove2.me/submissions/4d5b2bf5-737a-4955-8253-9ab3741584c8

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_01.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RegularPosCompl
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelRegionNormBound
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_4f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsometryOpNormBoundedByTwoFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SgInf GlobalTheory.SgInf.IsomBound
open GlobalTheory.SgInf.FrameBound
variable {n : ℕ} {ι : Type} [Fintype ι]
variable [DecidableEq ι]
namespace GlobalTheory.SgInf.IsomBound
theorem _root_.solution {H s : Matrix (Fin n) (Fin n) ℂ} (hH2 : H * H = 1) (hs : sᴴ * H * s = H) :
    IsUnit s.det := by
  have h1 : H.det * H.det = 1 := by rw [← det_mul, hH2, det_one]
  have h2 := congrArg Matrix.det hs
  rw [det_mul, det_mul] at h2
  have hH0 : H.det ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact zero_ne_one h1
  have h3 : H.det * (s.det * sᴴ.det) = H.det * 1 := by rw [mul_one]; linear_combination h2
  exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ hH0 h3)
end GlobalTheory.SgInf.IsomBound
