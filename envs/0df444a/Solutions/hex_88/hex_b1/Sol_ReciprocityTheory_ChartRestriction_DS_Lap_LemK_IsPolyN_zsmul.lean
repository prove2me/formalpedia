-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.IsPolyN.zsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:43:18.343987+00:00
-- url     : https://prove2.me/submissions/1f67b349-689a-4804-974e-fc049d921c29

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_d8.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_Expand
import Definitions.hex_48.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ProdShiftEeVOfCapelli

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
theorem _root_.solution {F : ℂ → X} {N : ℕ} (hF : IsPolyN F N) (z : ℤ) :
    IsPolyN (fun x => z • F x) N := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨fun k => z • c k, fun x => ?_⟩
  beta_reduce
  rw [hc, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm z (x ^ k) (c k)
end IsPolyN
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
