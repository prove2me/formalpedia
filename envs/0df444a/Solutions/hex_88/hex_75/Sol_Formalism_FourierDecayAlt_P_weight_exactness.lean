-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.weight_exactness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:53:00.044088+00:00
-- url     : https://prove2.me/submissions/ef8a9764-e729-4077-9fba-23be0e0c80e2

import Definitions.hex_66.hex_cd.Def_Formalism_HermitianCurvature_LetterProductDoubleDegreeCount
import Definitions.hex_3e.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DbarConjugationWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : C7.WExact := by
  intro TT Dr ζ h; unfold C7.Wz; rw [Complex.normSq_mul]
  have : Complex.normSq Dr ≠ 0 := by simpa using h
  rw [mul_div_mul_left _ _ this]
end Formalism.FourierDecayAlt.P
