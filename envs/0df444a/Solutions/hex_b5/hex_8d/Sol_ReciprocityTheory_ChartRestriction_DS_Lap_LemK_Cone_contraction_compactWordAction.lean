-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.contraction_compactWordAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:15.016161+00:00
-- url     : https://prove2.me/submissions/033f76e3-35ed-4134-8f07-cdfebeb8d5de

import Definitions.hex_ec.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SACommSES
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
import Theorems.hex_89.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_sT_sC
import Theorems.hex_38.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_tensV_eq
import Theorems.hex_3d.hex_19.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_KernelRelationLemmas_sT_sA
import Theorems.hex_b2.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sT_sA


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M] {MM : Type*} [AddCommGroup MM] [Module ℂ MM]
  {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
theorem _root_.solution (hV : IsKStableSub ε E V) (hE : IsGlRep E) (a b : Fin n) (hab : ε a = ε b)
    (x : KS (n := n) V) (c : Fin n) : sT E V (compactWordAction ε E V hV a b x) c = E a b (sT E V x c) := by
  rw [compactWordAction, LinearMap.sub_apply, map_sub, sT_sA ε E V hV hE a b hab, sT_sC, Pi.sub_apply, tensV_eq,
    add_sub_cancel_right]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
