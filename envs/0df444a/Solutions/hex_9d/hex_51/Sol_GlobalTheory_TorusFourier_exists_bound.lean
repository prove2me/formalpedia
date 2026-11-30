-- Prove2me | solution 1 for GlobalTheory.TorusFourier.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:18:38.559364+00:00
-- url     : https://prove2.me/submissions/e76bcb95-f246-4334-873f-01fa3edf08dc

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Theorems.hex_14.hex_b4.Thm_GlobalTheory_TorusFourier_exists_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
omit [MeasurableSpace W] [BorelSpace W]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] {f : W → ℂ}
    (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨n, ω, rfl⟩ := exists_basis L
  obtain ⟨C, hC⟩ := (ZSpan.fundamentalDomain_isBounded ω).isCompact_closure.exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  have h := hC _ (subset_closure (ZSpan.fract_mem_fundamentalDomain ω x))
  rw [← hf _ (ZSpan.floor ω x).2, ZSpan.fract, sub_add_cancel] at h
  exact h
end GlobalTheory.TorusFourier
