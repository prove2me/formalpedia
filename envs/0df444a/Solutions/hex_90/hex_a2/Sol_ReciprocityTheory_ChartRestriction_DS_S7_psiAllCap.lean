-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.psiAllCap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:53:28.445329+00:00
-- url     : https://prove2.me/submissions/56cb62b6-a9b4-4b01-82ff-39b907f5b22c

import Definitions.hex_8e.hex_0c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopContDiffOn
import Definitions.hex_cc.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiGelfand
import Definitions.hex_78.hex_fb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_Integr
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_96.hex_09.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_TopCap
import Theorems.hex_13.hex_00.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exists_mu
import Theorems.hex_e5.hex_45.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isMu_unique
import Theorems.hex_45.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_capelli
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
theorem _root_.solution : PsiAllCapStatement n := by
  intro ε lam h T hlam hgap hq
  obtain ⟨μ, hμ⟩ := exists_mu hlam
  refine ⟨PsiM T μ, fun k₁ k₂ g hg => psiM_equiv T μ k₁ k₂ hg, psiM_one T μ, psiM_smooth T μ hμ,
    fun g hg => psiM_casimir T μ hμ hg, fun k X hX => psiM_dec T μ hμ hlam hgap hq k hX,
    fun ν hν => ?_, fun k g hg => psiM_gelfand T μ hμ k hg, fun μ' hμ' X hX => ?_,
    fun Y g hg => psiM_capelli T μ hμ Y hg⟩
  · have := hν
    exact psiM_integrable T μ hμ hlam hgap hq ν
  · rw [isMu_unique hμ hμ']
    exact psiM_exp_formula T μ hX
end ReciprocityTheory.ChartRestriction.DS.S7
