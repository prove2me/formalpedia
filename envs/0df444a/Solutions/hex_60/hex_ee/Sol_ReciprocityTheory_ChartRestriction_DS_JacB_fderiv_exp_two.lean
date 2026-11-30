-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.JacB.fderiv_exp_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:14:21.378403+00:00
-- url     : https://prove2.me/submissions/8ffa8ad3-2273-42b6-8902-df60f1fa6bf4

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
import Theorems.hex_bc.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_fderiv_exp_eq
import Theorems.hex_41.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_exp_two
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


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
theorem _root_.solution {ε : Fin n → Bool} (y : PCoord ε → ℂ) (W : Matrix (Fin n) (Fin n) ℂ) :
    fderiv ℝ (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      ((2 : ℝ) • pmat y) W = NormedSpace.exp (pmat y) * shcAd y W * NormedSpace.exp (pmat y) := by
  apply fderiv_exp_eq
  have h := hasDerivAt_exp_two y W
  have e : (fun s : ℝ => NormedSpace.exp ((2 : ℂ) • pmat y + (s : ℂ) • W)) =
      fun s : ℝ => NormedSpace.exp ((2 : ℝ) • pmat y + s • W) := by
    funext s
    rw [two_smul, two_smul, Complex.coe_smul]
  rw [e] at h
  exact h
end ReciprocityTheory.ChartRestriction.DS.JacB
