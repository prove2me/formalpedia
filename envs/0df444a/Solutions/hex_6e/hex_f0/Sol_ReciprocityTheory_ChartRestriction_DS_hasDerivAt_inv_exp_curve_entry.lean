-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.hasDerivAt_inv_exp_curve_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:24:12.087288+00:00
-- url     : https://prove2.me/submissions/92d5311a-39b4-4ca3-9d2a-938344246219

import Definitions.hex_82.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefOfEmb
import Definitions.hex_5e.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_IsSmoothL2OfCasimirEigen
import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_d3.hex_a8.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IntegrableComplexContinuousBoundedSupport
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Theorems.hex_d7.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_unitary_group_inv_eq_conj
import Theorems.hex_50.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_J_conj_entry
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_J_conj_neg_mul_inv
import Theorems.hex_36.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_exp_curve_entry
import Theorems.hex_fa.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_exp_smul_mem_UJset
import Theorems.hex_89.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_smd_inUJ_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {g X : Matrix (Fin n) (Fin n) ℂ} (hg : inUJ ε g) (hX : inG ε X) (d c : Fin n) :
    HasDerivAt (fun t : ℝ => (g * NormedSpace.exp ((t : ℂ) • X))⁻¹ d c) (-(X * g⁻¹) d c) 0 := by
  have hcur : ∀ t : ℝ, inUJ ε (g * NormedSpace.exp ((t : ℂ) • X)) := fun t =>
    smd_inUJ_mul hg (exp_smul_mem_UJset hX t)
  have hfun : (fun t : ℝ => (g * NormedSpace.exp ((t : ℂ) • X))⁻¹ d c) = fun t : ℝ =>
      (if ε d then 1 else -1) * star ((g * NormedSpace.exp ((t : ℂ) • X)) c d) * (if ε c then 1 else -1) := by
    funext t
    rw [unitary_group_inv_eq_conj (hcur t), J_conj_entry, Matrix.conjTranspose_apply]
  have e : (-(X * g⁻¹)) d c = (if ε d then 1 else -1) * star ((g * X) c d) * (if ε c then 1 else -1) := by
    have e1 := J_conj_neg_mul_inv (g := g) hX
    rw [unitary_group_inv_eq_conj hg, ← e1, J_conj_entry, Matrix.conjTranspose_apply]
  rw [hfun]
  exact ((((hasDerivAt_exp_curve_entry g X c d).star).const_mul _).mul_const _).congr_deriv e.symm
end ReciprocityTheory.ChartRestriction.DS
