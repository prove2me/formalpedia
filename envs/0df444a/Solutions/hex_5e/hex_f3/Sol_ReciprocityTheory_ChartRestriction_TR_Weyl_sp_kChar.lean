-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_kChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:41:11.031166+00:00
-- url     : https://prove2.me/submissions/2a93d479-c3d6-4779-a988-c59d46073a9d

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_a6.hex_d2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj
import Theorems.hex_50.hex_de.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_tens_ne
import Theorems.hex_23.hex_25.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_tens_hw
import Theorems.hex_d7.hex_75.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_tens_uniq
import Theorems.hex_09.hex_47.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_rep_op
import Theorems.hex_b1.hex_17.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_trace_of_rep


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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS.S7
open Matrix TensorProduct ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution (Λ' : Fin n → ℝ) (T : KType ε Λ')
    (T1 : KType (fun _ : Fin (cnt ε true) => true) (fun r => Λ' (blk ε true r)))
    (T2 : KType (fun _ : Fin (cnt ε false) => true) (fun r => Λ' (blk ε false r))) (k : KG ε) :
    kChar T k = kChar T1 (sp_proj ε true k) * kChar T2 (sp_proj ε false k) := by
  unfold kChar
  rw [sp_trace_of_rep T (sp_rep T1 T2) _ (sp_tens_ne Λ' T1 T2) (sp_tens_hw Λ' T1 T2)
    (fun μ y hy h => sp_tens_uniq T1 T2 μ y hy h) k, sp_rep_op]
  rw [show ((mapL (T1.op (sp_proj ε true k)) (T2.op (sp_proj ε false k)) : _ →L[ℂ] _) : _ →ₗ[ℂ] _) =
      TensorProduct.map (T1.op (sp_proj ε true k) : T1.V →ₗ[ℂ] T1.V)
        (T2.op (sp_proj ε false k) : T2.V →ₗ[ℂ] T2.V) from toLinearMap_mapL _ _]
  exact LinearMap.trace_tensorProduct' _ _
end ReciprocityTheory.ChartRestriction.TR.Weyl
