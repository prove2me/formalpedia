-- Prove2me | solution 1 for GlobalTheory.SiegQ.tc_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:42:36.151737+00:00
-- url     : https://prove2.me/submissions/26f5d8ce-4f0b-456e-9d22-7d8949612f38

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr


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
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
namespace GlobalTheory.SiegQ
namespace _root_.GlobalTheory.SiegQ
theorem _root_.solution {F G : ℂ → ℂ} (h : ∀ z : ℂ, ‖z‖ < 1 → F z = G z) :
    _root_.GlobalTheory.SiegQ.tc F = _root_.GlobalTheory.SiegQ.tc G := by
  funext n
  unfold _root_.GlobalTheory.SiegQ.tc
  congr 1
  apply Filter.EventuallyEq.iteratedDeriv_eq
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz
  exact h z (by simpa using hz)
end _root_.GlobalTheory.SiegQ
end GlobalTheory.SiegQ
