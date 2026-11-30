-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.actR_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:51:42.107132+00:00
-- url     : https://prove2.me/submissions/ab717332-3d78-44b8-87ba-83ec0152a98e

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
import Definitions.hex_36.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBase
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_95.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_actR_continuous
import Theorems.hex_98.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_contDiffAt_of_exp
import Theorems.hex_45.hex_a0.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_contDiff_exp_alg
import Theorems.hex_cb.hex_d6.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_crd_pmat
import Theorems.hex_eb.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_exp_two_actR
import Theorems.hex_62.hex_c5.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_fderiv_exp_two_inj
import Theorems.hex_b3.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_pmat_contDiff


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
theorem _root_.solution {ε : Fin n → Bool} {g : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) :
    ContDiff ℝ 1 (actR (ε := ε) g) := by
  open Matrix.Norms.Operator in
  (refine contDiff_iff_contDiffAt.mpr fun z => ?_
   have hf := JacB.contDiffAt_of_exp (𝔸 := Matrix (Fin n) (Fin n) ℂ)
     (f := fun w => (2 : ℝ) • pmat (actR (ε := ε) g w)) (z := z)
     (((JacB.pmat_contDiff ε).continuous.comp (JacB.actR_continuous hg)).const_smul
       (2 : ℝ)).continuousAt
     (by
       refine ContDiffAt.congr_of_eventuallyEq
         ((((contDiff_const (c := gᴴ)).mul (JacB.contDiff_exp_alg.comp
           ((JacB.pmat_contDiff ε).const_smul (2 : ℝ)))).mul
             (contDiff_const (c := g))).contDiffAt)
         (Filter.Eventually.of_forall fun w => ?_)
       exact JacB.exp_two_actR hg w)
     (JacB.fderiv_exp_two_inj _)
   have h2 := (JacB.crdC ε).contDiff.contDiffAt.comp z (hf.const_smul (1 / 2 : ℝ))
   refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
   have e : (1 / 2 : ℝ) • (2 : ℝ) • pmat (actR (ε := ε) g w) = pmat (actR (ε := ε) g w) := by
     rw [smul_smul]
     norm_num
   show actR g w = JacB.crdC ε ((1 / 2 : ℝ) • (2 : ℝ) • pmat (actR (ε := ε) g w))
   rw [e]
   exact (JacB.crd_pmat _).symm)
end ReciprocityTheory.ChartRestriction.DS
