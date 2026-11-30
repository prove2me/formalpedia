-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.exists_re_inner_casimirK_layer_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:28:50.201923+00:00
-- url     : https://prove2.me/submissions/85ed1dd6-f56d-487d-9c99-2885695dd9ad

import Definitions.hex_64.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_LayerSpan
import Definitions.hex_e5.hex_1c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_Numerics
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_2d.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_WeightBound
import Theorems.hex_a4.hex_3e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_nsq_nonneg__b8329bf5ba4b
import Theorems.hex_a2.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_exists_weight_bound
import Theorems.hex_74.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_weight_layer_le
import Theorems.hex_35.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_finiteDimensional_layer
import Theorems.hex_1d.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_isKUnitary_of_isInfUnitary
import Theorems.hex_c5.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_layer_kStable
import Theorems.hex_df.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_re_inner_casimirK_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hE : IsGlRep E) (hU : IsInfUnitary ε E)
    (hVf : FiniteDimensional ℂ V) (hVK : IsKStableSub ε E V) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ k : ℕ, ∀ x ∈ layer ε E V k,
      RCLike.re (inner ℂ (casimirK ε E x) x) ≤ ((R + √2 * k) ^ 2 - nsq (rhoC ε)) * ‖x‖ ^ 2 := by
  obtain ⟨R, hR0, hR⟩ := exists_weight_bound hU hVf hVK
  refine ⟨R, hR0, fun k x hx => ?_⟩
  refine re_inner_casimirK_le hE (isKUnitary_of_isInfUnitary hU) (finiteDimensional_layer hVf k)
    (layer_kStable hE hVK k) _ (fun w hw hw0 μ hμ => ?_) x hx
  unfold casValK
  have h := weight_layer_le hE hU hVf hVK hR k hw hw0 hμ.1
  have h0 : 0 ≤ nsq (μ + rhoC ε) := nsq_nonneg' _
  have h1 : nsq (μ + rhoC ε) ≤ (R + √2 * k) ^ 2 := by
    rw [← Real.sq_sqrt h0]
    first
      | exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
      | exact pow_le_pow_left (Real.sqrt_nonneg _) h 2
      | gcongr
  linarith
end ReciprocityTheory.ChartRestriction.DS
