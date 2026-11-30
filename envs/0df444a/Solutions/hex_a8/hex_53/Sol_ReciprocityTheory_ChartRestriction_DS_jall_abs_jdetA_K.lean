-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.jall_abs_jdetA_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:22:26.77214+00:00
-- url     : https://prove2.me/submissions/2574a54e-92ee-4789-bc50-1a84f61d85f3

import Definitions.hex_36.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBase
import Definitions.hex_06.hex_49.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacAll
import Theorems.hex_76.hex_10.Thm_ReciprocityTheory_ChartRestriction_DS_jall_abs_det_adKL
import Theorems.hex_87.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_jall_fderiv_K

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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) :
    |jdetA (toMK k) z| = 1 := by
  unfold jdetA
  rw [jall_fderiv_K]
  exact jall_abs_det_adKL k⁻¹
end ReciprocityTheory.ChartRestriction.DS
