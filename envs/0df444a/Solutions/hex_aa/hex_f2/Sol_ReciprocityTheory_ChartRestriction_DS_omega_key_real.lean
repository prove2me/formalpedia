-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.omega_key_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:26:58.689319+00:00
-- url     : https://prove2.me/submissions/dd944b88-7a2f-4247-b0ad-14e0ce45aed1

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_bb.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaA
import Theorems.hex_a5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_card_LoOm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : (2 : ℝ) ^ (N * (N - 1) / 2) * 2 ^ (N * (N - 1) / 2) *
    (Real.sqrt Real.pi ^ N * (Real.pi / 2) ^ Fintype.card (LoOm N)) ^ 2 = Real.pi ^ (N * N) := by
  have hK : Fintype.card (LoOm N) = N * (N - 1) / 2 := by
    have h := card_LoOm (N := N)
    rw [Nat.mul_sub_one]
    generalize N * N = M at h ⊢
    omega
  rw [← hK]
  have h := card_LoOm (N := N)
  set K := Fintype.card (LoOm N)
  have hpi : (Real.sqrt Real.pi) ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have e1 : (Real.sqrt Real.pi ^ N) ^ 2 = Real.pi ^ N := by
    rw [← pow_mul, mul_comm, pow_mul, hpi]
  have e3 : Real.pi ^ (N * N) = Real.pi ^ N * Real.pi ^ K * Real.pi ^ K := by
    rw [← h, pow_add, two_mul, pow_add, mul_assoc]
  rw [mul_pow, e1, e3, div_pow]
  field_simp
end ReciprocityTheory.ChartRestriction.DS
