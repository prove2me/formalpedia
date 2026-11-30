-- Prove2me | solution 1 for BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-03T14:49:31.478317+00:00
-- url     : https://prove2.me/submissions/9d7be834-39c5-4693-a5b0-2de6902c4611

-- Generated from ChapterFriedrichsCanonical.lean — solution of BookProof.FriedrichsCanonical.qgOneParticleHermite_friedrichs_canonical
import Mathlib
import Definitions.hex_2f.hex_a3.Def_ChapterFriedrichsCanonical
import Theorems.hex_5b.hex_75.Thm_BookProof_FriedrichsCanonical_friedrichsOp_isPositiveSelfAdjointExtension
import Theorems.hex_91.hex_97.Thm_BookProof_QgHermiteFriedrichs_continuous_scalaronW
import Theorems.hex_20.hex_93.Thm_BookProof_QgHermiteFriedrichs_expBounded_scalaronW
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_ac.hex_ad.Def_ChapterComplexShiftCore
import Definitions.hex_ee.hex_86.Def_ChapterFriedrichsExtension
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_87.hex_85.Def_ChapterQgHermiteFriedrichs
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Theorems.hex_6e.hex_72.Thm_BookProof_FriedrichsCanonical_qgScalaronPosSymOp_dense
open BookProof.FriedrichsCanonical




open BookProof.FarisLavine BookProof.YangMillsFriedrichs BookProof.HashimotoShiftInvert
open BookProof.FriedrichsExtension BookProof.FriedrichsExtension.FormDom
open BookProof.HermiteProductCore
open BookProof.QgHermiteFriedrichs
open BookProof.YangMillsFriedrichs

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {D : Submodule ℂ F}

set_option maxHeartbeats 1000000 in
theorem solution (M alpha : ℝ) (hM : 0 < M) (halpha : 0 < alpha) :
    IsPositiveSelfAdjointExtension
      (hamCore (scalaronW M alpha) (continuous_scalaronW M alpha) (expBounded_scalaronW M alpha hM))
      (friedrichsOp (qgScalaronPosSymOp M alpha hM halpha)
        (qgScalaronPosSymOp_dense M alpha hM halpha)) :=
  friedrichsOp_isPositiveSelfAdjointExtension (qgScalaronPosSymOp M alpha hM halpha)
      (qgScalaronPosSymOp_dense M alpha hM halpha)
