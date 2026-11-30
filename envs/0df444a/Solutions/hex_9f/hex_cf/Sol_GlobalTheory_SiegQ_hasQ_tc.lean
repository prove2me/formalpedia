-- Prove2me | solution 1 for GlobalTheory.SiegQ.hasQ_tc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:29.962791+00:00
-- url     : https://prove2.me/submissions/da55821a-444c-409c-adbd-2503a3c8ca93

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_09.hex_e9.Thm_GlobalTheory_SiegQ_norm_qv_lt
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
theorem _root_.solution {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 1)) {M : ℕ} (hM : 0 < M) :
    _root_.GlobalTheory.QFam.HasQ M (fun τ => F (_root_.GlobalTheory.SiegQ.qv M τ)) (_root_.GlobalTheory.SiegQ.tc F) := by
  unfold _root_.GlobalTheory.QFam.HasQ
  intro τ
  have hz : _root_.GlobalTheory.SiegQ.qv M τ ∈ Metric.ball (0 : ℂ) 1 := by
    simpa using _root_.GlobalTheory.SiegQ.norm_qv_lt hM τ
  have h := Complex.hasSum_taylorSeries_on_ball hF hz
  have heq : (fun n : ℕ => _root_.GlobalTheory.SiegQ.tc F n *
      Complex.exp (2 * Real.pi * Complex.I * n * τ / M)) =
      fun n : ℕ => (n.factorial : ℂ)⁻¹ • (_root_.GlobalTheory.SiegQ.qv M τ - 0) ^ n • iteratedDeriv n F 0 := by
    funext n
    have hexp : Complex.exp (2 * Real.pi * Complex.I * n * τ / M) = _root_.GlobalTheory.SiegQ.qv M τ ^ n := by
      rw [_root_.GlobalTheory.SiegQ.qv, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [hexp, _root_.GlobalTheory.SiegQ.tc, sub_zero, smul_eq_mul, smul_eq_mul]
    ring
  rw [heq]
  exact h
end _root_.GlobalTheory.SiegQ
end GlobalTheory.SiegQ
