-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GaugeSpanK.prod_le_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:58.021585+00:00
-- url     : https://prove2.me/submissions/152ec749-5a97-4257-a2d0-0f9f9a1bbe03

import Mathlib
import Definitions.hex_85.hex_7a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteGlobalStability_GenStable
import Definitions.hex_66.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaugeSmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GaugeSpanK
open Ad3 Ad3.K Ad3.K.GPK
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.GaugeSpanK
theorem _root_.solution (f : InfinitePlace K → ℝ) (M : ℝ) (h0 : ∀ w, 0 ≤ f w) (hM : ∀ w, f w ≤ M) :
    ∏ w : InfinitePlace K, f w ^ w.mult ≤ M ^ ∑ w : InfinitePlace K, w.mult := by
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod (fun w _ => pow_nonneg (h0 w) _) fun w _ => pow_le_pow_left₀ (h0 w) (hM w) _
end GlobalTheory.CompanionTheory.GaugeSpanK
