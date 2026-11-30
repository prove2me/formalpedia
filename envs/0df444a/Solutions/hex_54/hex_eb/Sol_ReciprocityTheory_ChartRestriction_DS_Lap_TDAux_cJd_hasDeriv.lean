-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.cJd_hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:24:00.371399+00:00
-- url     : https://prove2.me/submissions/f2d20069-99e7-472b-8009-4f75fc80c14f

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_4a.hex_51.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_LholClmEventually
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_cb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_CoefXHasDeriv
import Theorems.hex_b2.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_jX
import Theorems.hex_d5.hex_11.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cJd_eq
import Theorems.hex_26.hex_9b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_cLclm_apply
import Theorems.hex_a9.hex_f8.Thm_Formalism_REAL_hasDerivAt_mul_exp_smul_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution (x₁ β : Fin (2 * r + k + 1) → ℂ) {g X : Mat k r} (hg : Formalism.REAL.inUJ ε g)
    (hX : Formalism.REAL.inG ε X) :
    HasDerivAt (fun t : ℝ => cJd x₁ β (g * NormedSpace.exp ((t : ℂ) • X)))
      (-(β ⬝ᵥ (X *ᵥ ((Formalism.REAL.Jm ε * gᴴ * Formalism.REAL.Jm ε) *ᵥ x₁)))) 0 := by
  have h1 := (cLclm ε x₁ β).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (Formalism.REAL.hasDerivAt_mul_exp_smul_zero g X)
  have e : (fun t : ℝ => cJd x₁ β (g * NormedSpace.exp ((t : ℂ) • X))) =
      (⇑(cLclm ε x₁ β) ∘ fun t : ℝ => g * NormedSpace.exp ((t : ℂ) • X)) := by
    funext t
    rw [Function.comp_apply, cLclm_apply]
    exact cJd_eq x₁ β (Formalism.REAL.curve_mem_indefinite_unitary hg hX t)
  have e2 : cLclm ε x₁ β (g * X) = -(β ⬝ᵥ (X *ᵥ ((Formalism.REAL.Jm ε * gᴴ * Formalism.REAL.Jm ε) *ᵥ x₁))) := by
    rw [cLclm_apply, cL, jX hX, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]
  rw [e, ← e2]
  exact h1
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
