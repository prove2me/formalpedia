-- Prove2me | solution 1 for GlobalTheory.SiegQ.summable_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:05.526953+00:00
-- url     : https://prove2.me/submissions/fcd4375c-b323-4171-8a12-408ff4f2e46b

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open GlobalTheory.Sieg GlobalTheory.QFam Filter
open GlobalTheory GlobalTheory.SiegQ
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
theorem _root_.solution {M : ℕ} (hM : 0 < M) {w : ℂ} (hw : ‖w‖ ≤ 1) {e : ℕ} (he : 0 < e) {z : ℂ}
    (hz : ‖z‖ < 1) : Summable fun m : ℕ => ‖-(w * z ^ (e + m * M))‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le hM hw he le_rfl hz)
    ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hz))
end GlobalTheory.SiegQ
