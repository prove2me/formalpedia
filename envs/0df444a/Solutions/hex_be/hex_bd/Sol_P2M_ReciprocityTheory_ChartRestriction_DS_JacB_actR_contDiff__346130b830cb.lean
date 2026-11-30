-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_JacB_actR_contDiff__346130b830cb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:40:33.693163+00:00
-- url     : https://prove2.me/submissions/95f579f2-ad1e-43ed-9bb5-9d3f1ebe4672

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
import Theorems.hex_45.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_contDiff_exp_alg
import Theorems.hex_98.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_contDiffAt_of_exp
import Theorems.hex_cb.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_crd_pmat
import Theorems.hex_eb.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_exp_two_actR
import Theorems.hex_b3.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_pmat_contDiff
import Theorems.hex_95.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_actR_continuous
import Theorems.hex_62.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_fderiv_exp_two_inj
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    ContDiff ℝ 1 (actR (ε := ε) g) := by
  have h1 : ContDiff ℝ 1 (fun z : PCoord ε → ℂ => (2 : ℝ) • pmat (actR g z)) := by
    refine contDiff_iff_contDiffAt.2 fun z => contDiffAt_of_exp ?_ ?_ (fderiv_exp_two_inj _)
    · exact (((pmat_contDiff ε).continuous.comp (actR_continuous hg)).const_smul (2 : ℝ)).continuousAt
    · exact (((contDiff_const (c := gᴴ)).mul
        (contDiff_exp_alg.comp ((pmat_contDiff ε).const_smul (2 : ℝ)))).mul
        (contDiff_const (c := g))).contDiffAt.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => exp_two_actR hg w)
  have h2 := ((crdC ε).contDiff.comp h1).const_smul (1 / 2 : ℝ)
  convert h2 using 1
  funext z
  change actR g z = (1 / 2 : ℝ) • crdLin ε ((2 : ℝ) • pmat (actR g z))
  rw [map_smul, crd_pmat, smul_smul]
  norm_num
end ReciprocityTheory.ChartRestriction.DS.JacB
