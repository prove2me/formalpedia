-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.le_of_isBigO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:15:14.757587+00:00
-- url     : https://prove2.me/submissions/14fbfcbd-9b8e-4696-b698-dc0d1bc72ccb

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
import Theorems.hex_89.hex_8b.Thm_PositivityTheory_UnitarySelfGeneration_GMon_analyticAt_update_right
import Theorems.hex_fa.hex_83.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_tendsto_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable {A : FinHolAtlas e X} {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {W : Fin n → Set X}
namespace PositivityTheory.UnitarySelfGeneration.CSnc
theorem _root_.solution (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) {y : X} (hy : y ∈ ψ.source) {i : Fin e}
    (hi : ψ y i = 0) {a b : ℕ} (h : (fun w => ψ w i ^ a) =O[𝓝 y] fun w => ψ w i ^ b) : b ≤ a := by
  by_contra hab
  push Not at hab
  have t1 : Tendsto (fun t : ℂ => Function.update (ψ y) i t) (𝓝 0) (𝓝 (ψ y)) := by
    have := (GMon.analyticAt_update_right i (ψ y) 0).continuousAt.tendsto
    rwa [show Function.update (ψ y) i 0 = ψ y by rw [← hi, Function.update_eq_self]] at this
  have h1 := h.comp_tendsto ((tendsto_symm ψ hy).comp t1)
  have h2 : ∀ c : ℕ, ((fun w => ψ w i ^ c) ∘ ψ.symm ∘ fun t : ℂ => Function.update (ψ y) i t) =ᶠ[𝓝 0]
      fun t => t ^ c := fun c => by
    filter_upwards [t1 (ψ.open_target.mem_nhds (ψ.map_source hy))] with t ht
    simp only [Function.comp_apply]
    rw [ψ.right_inv ht]
    simp only [Function.update_self]
  have h3 := (h1.congr' (h2 a) (h2 b)).trans_isLittleO (isLittleO_pow_pow hab)
  refine isLittleO_irrefl ?_ h3
  refine Frequently.filter_mono (Eventually.frequently (f := 𝓝[≠] (0 : ℂ)) ?_) nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with t ht using pow_ne_zero _ ht
end PositivityTheory.UnitarySelfGeneration.CSnc
