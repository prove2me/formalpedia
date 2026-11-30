-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.JacB.shcAd_fderiv_actR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:20.547341+00:00
-- url     : https://prove2.me/submissions/43db78f5-f097-4a18-ae54-d0c313ed2b00

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
import Theorems.hex_8d.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_hasFDerivAt_exp_alg
import Theorems.hex_eb.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_exp_two_actR
import Theorems.hex_60.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_fderiv_exp_two
import Theorems.hex_ff.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_JacB_conj_cancel
import Theorems.hex_be.hex_bd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_JacB_actR_contDiff__346130b830cb
import Theorems.hex_ac.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_actR_exp_zero
import Theorems.hex_dd.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_exp_pmat_inUJ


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
theorem _root_.solution {ε : Fin n → Bool} (y v : PCoord ε → ℂ) :
    shcAd y (pmat (fderiv ℝ (actR (ε := ε) (NormedSpace.exp (pmat y))) 0 v)) = pmat v := by
  have hg := exp_pmat_inUJ y
  have hY : (NormedSpace.exp (pmat y))ᴴ = NormedSpace.exp (pmat y) := (pmat_isHermitian y).exp
  have hD := ((actR_contDiff' hg).differentiable one_ne_zero 0).hasFDerivAt
  set D := fderiv ℝ (actR (ε := ε) (NormedSpace.exp (pmat y))) 0
  have h1 := ((pmatC ε).hasFDerivAt.comp 0 hD).const_smul (2 : ℝ)
  have h2 : HasFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (fderiv ℝ (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
        ((2 : ℝ) • pmat y)) ((2 : ℝ) • pmat (actR (NormedSpace.exp (pmat y)) (0 : PCoord ε → ℂ))) := by
    rw [actR_exp_zero]; exact hasFDerivAt_exp_alg _
  have h3 := HasFDerivAt.comp (0 : PCoord ε → ℂ) h2 h1
  have h4 := ((pmatC ε).hasFDerivAt (x := 0)).const_smul (2 : ℝ)
  have h5 : HasFDerivAt (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ)
        ((2 : ℝ) • pmatC ε (0 : PCoord ε → ℂ)) := by
    rw [map_zero, smul_zero]; exact hasFDerivAt_exp_zero
  have h6 := ((HasFDerivAt.comp (0 : PCoord ε → ℂ) h5 h4).const_mul
    (NormedSpace.exp (pmat y))).mul_const' (NormedSpace.exp (pmat y))
  have h7 := h3.unique (h6.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by
    have := exp_two_actR hg z
    rw [hY] at this
    exact this))
  have h8 := congrArg (fun T => T v) h7
  have h9 : fderiv ℝ (NormedSpace.exp : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      ((2 : ℝ) • pmat y) ((2 : ℝ) • pmat (D v)) =
      NormedSpace.exp (pmat y) * ((2 : ℝ) • pmat v) * NormedSpace.exp (pmat y) := h8
  rw [fderiv_exp_two] at h9
  have h10 : shcAdLin y ((2 : ℝ) • pmat (D v)) = (2 : ℝ) • pmat v := conj_cancel h9
  rw [map_smul] at h10
  exact smul_right_injective _ (two_ne_zero (α := ℝ)) h10
end ReciprocityTheory.ChartRestriction.DS.JacB
