-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.IsPolyN.affine_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:43:16.499169+00:00
-- url     : https://prove2.me/submissions/82ebdfc5-c6c3-4897-8360-e6547ae85efd

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli
import Theorems.hex_c2.hex_c7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sum_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
namespace IsPolyN
theorem _root_.solution {R : Type*} [Ring R] [Algebra ℂ R] {F : ℂ → R} {N : ℕ} (hF : IsPolyN F N)
    (A B : R) : IsPolyN (fun x => (A + x • B) * F x) (N + 1) := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨fun k => (if k < N then A * c k else 0) + if k = 0 then 0 else B * c (k - 1), fun x => ?_⟩
  beta_reduce
  have e : (A + x • B) * F x =
      ∑ k ∈ range N, x ^ k • (A * c k) + x • ∑ k ∈ range N, x ^ k • (B * c k) := by
    rw [hc, add_mul, Finset.mul_sum, Finset.mul_sum, Finset.smul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => mul_smul_comm _ _ _
    · exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc, mul_smul_comm]
  rw [e, sum_shift]
end IsPolyN
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
