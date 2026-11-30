-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.psiAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:19:29.641824+00:00
-- url     : https://prove2.me/submissions/dc53824f-4fe5-46ab-849e-7bcc154e2a40

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_52.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsOfFormula
import Definitions.hex_02.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExistsMu
import Definitions.hex_78.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Integr
import Definitions.hex_cf.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_GelfandG
import Definitions.hex_0c.hex_9d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMExpFormula
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Theorems.hex_13.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exists_mu
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isMu_unique
import Theorems.hex_35.hex_35.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_casimir
import Theorems.hex_71.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_dec
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_equiv
import Theorems.hex_50.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_exp_formula
import Theorems.hex_4e.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_gelfand
import Theorems.hex_a4.hex_36.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_integrable
import Theorems.hex_de.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_one
import Theorems.hex_75.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped ComplexOrder ContDiff ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution : PsiAllStatement n := by
  unfold PsiAllStatement
  intro ε lam h T hHC hgap hq
  obtain ⟨μ, hμ⟩ := exists_mu hHC
  refine ⟨PsiM T μ, fun k₁ k₂ g hg => psiM_equiv T μ k₁ k₂ hg, psiM_one T μ, psiM_smooth T μ hμ,
    fun g hg => psiM_casimir T μ hμ hg, fun k X hX => psiM_dec T μ hμ hHC hgap hq k hX,
    fun ν hν => ?_, fun k g hg => psiM_gelfand T μ hμ k hg, fun μ' hμ' X hX => ?_⟩
  · haveI := hν
    exact psiM_integrable T μ hμ hHC hgap hq ν
  · rw [isMu_unique hμ hμ']
    exact psiM_exp_formula T μ hX
end ReciprocityTheory.ChartRestriction.DS.S7
