-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.S7.psiM_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:13:23.763683+00:00
-- url     : https://prove2.me/submissions/993e5cae-9b95-495d-b988-85bd3c305cd4

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_db.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiMLocal
import Definitions.hex_04.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasLPsM
import Definitions.hex_32.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChain
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Theorems.hex_49.hex_a2.Thm_ReciprocityTheory_ChartRestriction_DS_S7_casL_psM
import Theorems.hex_94.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_S7_contDiffOn_of_local
import Theorems.hex_ea.hex_50.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_local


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
variable {ε : Fin n → Bool} {lam : Fin n → ℝ}
namespace ReciprocityTheory.ChartRestriction.DS.S7
theorem _root_.solution (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (hμ : IsMu lam μ) :
    SmoothOnGV ε (PsiM T μ) := by
  intro g₀ hg₀
  obtain ⟨U, hUo, hpU, hd, -, -⟩ := casL_psM T μ lam hμ
  obtain ⟨W, k₀, hWo, hgW, hWU, hloc⟩ := psiM_local T μ hμ U hUo hpU hg₀
  refine ⟨W, fun g => ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀) (psM T μ (g⁻¹ * toMK k₀)),
    hWo, hgW, ?_, fun g hg hgu => by rw [hloc g hg hgu]; rfl⟩
  exact contDiffOn_of_local hUo
    ((ContinuousLinearMap.mul ℂ (T.V →L[ℂ] T.V) (T.op k₀)).differentiable.comp_differentiableOn hd) hWo hWU
end ReciprocityTheory.ChartRestriction.DS.S7
