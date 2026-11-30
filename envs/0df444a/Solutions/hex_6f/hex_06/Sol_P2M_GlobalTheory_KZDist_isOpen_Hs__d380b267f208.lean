-- Prove2me | solution 1 for P2M_GlobalTheory_KZDist_isOpen_Hs__d380b267f208
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:42:19.836192+00:00
-- url     : https://prove2.me/submissions/39d0841a-0669-44a4-b17c-f7b0b69bc8ac

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_ba.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SgDistribution
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Definitions.hex_b7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAdmissibleSmoothingFactorDividedIndices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
noncomputable section
open GlobalTheory GlobalTheory.KZDist
namespace GlobalTheory.KZDist
theorem _root_.solution : IsOpen Hs := isOpen_lt continuous_const Complex.continuous_im
end GlobalTheory.KZDist
