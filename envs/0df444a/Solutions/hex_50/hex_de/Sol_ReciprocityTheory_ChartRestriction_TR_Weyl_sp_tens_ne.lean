-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_tens_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:16:45.703457+00:00
-- url     : https://prove2.me/submissions/33fd870f-ab06-440e-b0db-1169ab8756fb

import Definitions.hex_81.hex_66.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_Statement
import Definitions.hex_b0.hex_7e.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitD
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_a6.hex_d2.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SpBlkSurj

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
theorem _root_.solution (Λ' : Fin n → ℝ) (T1 : KType (fun _ : Fin (cnt ε true) => true) (fun r => Λ' (blk ε true r)))
    (T2 : KType (fun _ : Fin (cnt ε false) => true) (fun r => Λ' (blk ε false r))) :
    (T1.w ⊗ₜ[ℂ] T2.w) ≠ 0 := by
  intro h
  have e := norm_tmul T1.w T2.w (𝕜 := ℂ)
  rw [h, norm_zero, T1.w_norm, T2.w_norm] at e
  norm_num at e
end ReciprocityTheory.ChartRestriction.TR.Weyl
