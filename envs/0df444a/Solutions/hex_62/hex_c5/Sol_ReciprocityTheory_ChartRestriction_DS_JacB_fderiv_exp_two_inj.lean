-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.JacB.fderiv_exp_two_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:25:21.992958+00:00
-- url     : https://prove2.me/submissions/5eb1d8b8-366e-4a67-80c4-d9b83b6de1c4

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
import Theorems.hex_42.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_shcAd_eq_zero
import Theorems.hex_60.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_fderiv_exp_two
import Theorems.hex_ff.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_conj_cancel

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
open scoped InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.JacB
variable {n : ℕ}
open scoped Matrix.Norms.Operator
namespace ReciprocityTheory.ChartRestriction.DS.JacB
theorem _root_.solution {ε : Fin n → Bool} (y : PCoord ε → ℂ) :
    Function.Injective (fderiv ℝ (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      ((2 : ℝ) • pmat y)) := by
  intro W1 W2 hW
  have h0 : fderiv ℝ (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      ((2 : ℝ) • pmat y) (W1 - W2) = 0 := by
    rw [map_sub, hW, sub_self]
  rw [fderiv_exp_two] at h0
  have h1 : shcAd y (W1 - W2) = 0 :=
    conj_cancel (X := pmat y) (by rw [h0, Matrix.mul_zero, Matrix.zero_mul])
  exact sub_eq_zero.mp (shcAd_eq_zero y h1)
end ReciprocityTheory.ChartRestriction.DS.JacB
