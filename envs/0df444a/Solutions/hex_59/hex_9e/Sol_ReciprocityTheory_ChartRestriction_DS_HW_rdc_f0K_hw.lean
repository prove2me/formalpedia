-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.rdc_f0K_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:48:38.637179+00:00
-- url     : https://prove2.me/submissions/66378103-1600-4617-8e0b-edca4f119f4c

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_28.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_InhabA
import Definitions.hex_91.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelFun
import Theorems.hex_7c.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_rdc
import Theorems.hex_3f.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_line
import Theorems.hex_03.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_blk_tv
import Theorems.hex_7d.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_bd_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (ε : Fin n → Bool) {m : Fin n → ℤ} (hm : NonnegDom ε m) {a b : Fin n} (hab : a < b)
    (he : ε a = ε b) (x : KG ε) : rdc ε (Matrix.single a b 1) (f0K ε m) x = 0 := by
  rw [hwmf_rdc, hwmf_bd_single ε he]
  have h1 := hwmf_line ε m (toMK x) (single a b 1)
  have hc : (fun s : ℂ => f0 ε m (toMK x * (1 + s • single a b (1 : ℂ)))) = fun _ => f0 ε m (toMK x) := by
    funext s
    unfold f0
    simp only [hwmf_blk_tv ε hab he]
  rw [hc] at h1
  exact h1.unique (hasDerivAt_const _ _)
end ReciprocityTheory.ChartRestriction.DS.HW
