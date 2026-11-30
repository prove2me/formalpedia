-- Prove2me | solution 1 for GlobalTheory.SiegQ.tc_mul_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:31:03.707732+00:00
-- url     : https://prove2.me/submissions/dc22d097-9e57-4252-90b1-6eeab02e2876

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
theorem _root_.solution {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) (w : ℂ) {e n : ℕ}
    (h : n < e) : tc (fun z => F z * (1 - w * z ^ e)) n = tc F n := by
  rw [tc_mul hF (by fun_prop), tc_lin, conv, Finset.sum_eq_single (n, 0)]
  · simp [show (0 : ℕ) ≠ e by omega]
  · intro p hp hne
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have h2 : p.2 ≠ 0 := fun h2 => hne (Prod.ext (by simp; omega) h2)
    simp [h2, show p.2 ≠ e by omega]
  · simp
end GlobalTheory.SiegQ
