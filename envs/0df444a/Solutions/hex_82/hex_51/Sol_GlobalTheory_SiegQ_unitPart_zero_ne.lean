-- Prove2me | solution 1 for GlobalTheory.SiegQ.unitPart_zero_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:32.012315+00:00
-- url     : https://prove2.me/submissions/4b2293c1-67ac-4a58-b516-99f8da86546c

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_44.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelLinearOperations
import Definitions.hex_78.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelMulOfPosLevel
import Definitions.hex_20.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasQExpansionOfLevelCoeffAndFunctionUnique
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Theorems.hex_6d.hex_56.Thm_GlobalTheory_SiegQ_ep_zero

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
open scoped UpperHalfPlane MatrixGroups Manifold Topology
open Filter
variable {R : Subring ℂ}
namespace GlobalTheory.SiegQ
namespace _root_.GlobalTheory.SiegQ
theorem _root_.solution {c M a : ℕ} (hc : 0 < c) (hM : 0 < M) (ha : a < M)
    {v : ℂ} (hv : v ≠ 0)
    (h : M ∣ c * a → v ^ c ≠ 1) : _root_.GlobalTheory.SiegQ.unitPart c M a v 0 ≠ 0 := by
  have hE : 0 < (c * a / M + 1) * M - c * a := by
    have := Nat.lt_div_mul_add (a := c * a) hM
    rw [add_mul, one_mul]
    omega
  have h1 := _root_.GlobalTheory.SiegQ.ep_zero M v (by omega : 0 < M + a)
  have h2 := _root_.GlobalTheory.SiegQ.ep_zero M v⁻¹ (by omega : 0 < M - a)
  have h3 := _root_.GlobalTheory.SiegQ.ep_zero M (v ^ c) (by positivity : 0 < M + c * a)
  have h4 := _root_.GlobalTheory.SiegQ.ep_zero M (v ^ c)⁻¹ hE
  simp only [_root_.GlobalTheory.SiegQ.unitPart, h1, h2, h3, h4, one_pow, inv_one, mul_one, one_mul]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact zpow_ne_zero _ (neg_ne_zero.mpr hv)
  · rcases Nat.eq_zero_or_pos a with rfl | ha0
    · have hv1 : v ^ c ≠ 1 := h (by simp)
      have hv1' : v ≠ 1 := by
        rintro rfl
        simp at hv1
      simp only [mul_zero, pow_zero, mul_one]
      exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hv1')))
        (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hv1)))
    · have hca : c * a ≠ 0 := by positivity
      simp [zero_pow ha0.ne', zero_pow hca]
  · rw [Finset.prod_ne_zero_iff]
    intro m hm
    refine mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hv)) (inv_ne_zero ?_)
    rcases Nat.eq_zero_or_pos (c * a - (m + 1) * M) with h0 | h0
    · rw [h0, pow_zero, mul_one, sub_ne_zero]
      refine (h ?_).symm
      have hm' : m + 1 ≤ c * a / M := Finset.mem_range.mp hm
      have hle : (m + 1) * M ≤ c * a := (Nat.le_div_iff_mul_le hM).mp hm'
      have heq : c * a = (m + 1) * M := by omega
      exact ⟨m + 1, by rw [heq, mul_comm]⟩
    · rw [zero_pow h0.ne']
      simp
end _root_.GlobalTheory.SiegQ
end GlobalTheory.SiegQ
