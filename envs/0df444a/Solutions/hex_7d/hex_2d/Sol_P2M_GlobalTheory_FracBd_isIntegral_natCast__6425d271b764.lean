-- Prove2me | solution 1 for P2M_GlobalTheory_FracBd_isIntegral_natCast__6425d271b764
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:15:48.475079+00:00
-- url     : https://prove2.me/submissions/d01cba81-c2dd-40e2-9a1a-6330ef1d9b58

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_ce.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficientsStatement
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerSlActionRowVectorStatement
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_a4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitJPolynomialBoundedDenominators

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups UpperHalfPlane
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.Sieg
open GlobalTheory GlobalTheory.FracBd
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
namespace GlobalTheory.FracBd
theorem _root_.solution (n : ℕ) : IsIntegral ℤ (n : Ω) := by
  simpa using (isIntegral_algebraMap (R := ℤ) (A := Ω) (x := (n : ℤ)))
end GlobalTheory.FracBd
