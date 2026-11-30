-- Prove2me | solution 1 for GlobalTheory.SiegQ.Good.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:27.7468+00:00
-- url     : https://prove2.me/submissions/77c77473-0220-4577-9a04-0330aba8f9a0

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_SiegQ_tc_zero
import Theorems.hex_51.hex_57.Thm_GlobalTheory_SiegQ_tc_congr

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
namespace Good
theorem _root_.solution {F : ℂ → ℂ} (hF : Good R F) (h0 : ∀ z : ℂ, ‖z‖ < 1 → F z ≠ 0) (hi : (F 0)⁻¹ ∈ R) :
    Good R fun z => (F z)⁻¹ := by
  have hd : DifferentiableOn ℂ (fun z => (F z)⁻¹) (Metric.ball 0 1) :=
    hF.1.inv fun z hz => h0 z (by simpa using hz)
  refine ⟨hd, fun n => ?_⟩
  have hc : conv (tc F) (tc fun z => (F z)⁻¹) = fun n => if n = 0 then 1 else 0 := by
    rw [← tc_mul hF.1 hd, ← tc_const]
    exact tc_congr fun z hz => mul_inv_cancel₀ (h0 z hz)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simpa [tc_zero] using hi
    · have h := congrFun hc (n + 1)
      simp only [conv, Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, tc_zero,
        Nat.succ_ne_zero, if_false] at h
      have h1 := h0 0 (by simp)
      have : tc (fun z => (F z)⁻¹) (n + 1) = -(F 0)⁻¹ * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          tc F (p.1 + 1) * tc (fun z => (F z)⁻¹) p.2 := by
        have h' : F 0 * tc (fun z => (F z)⁻¹) (n + 1) + ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          tc F (p.1 + 1) * tc (fun z => (F z)⁻¹) p.2 = 0 := by simpa using h
        apply mul_left_cancel₀ h1
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ h1]
        linear_combination h'
      rw [this]
      refine R.mul_mem (R.neg_mem hi) (R.sum_mem fun p hp => R.mul_mem (hF.2 _) (ih _ ?_))
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      omega
end Good
end GlobalTheory.SiegQ
