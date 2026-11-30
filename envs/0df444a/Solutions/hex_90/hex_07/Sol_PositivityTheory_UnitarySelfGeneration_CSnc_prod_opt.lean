-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.prod_opt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:01:37.518498+00:00
-- url     : https://prove2.me/submissions/11ec34d7-331b-4be0-b34b-92a0262ca51b

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt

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
theorem _root_.solution {σ : Fin n → Option (Fin e)} (hσ : ∀ k k' i, σ k = some i → σ k' = some i → k = k')
    (f : Fin e → ℂ) (hf : ∀ i, f i ≠ 1 → ∃ k, σ k = some i) : ∏ k, (σ k).elim 1 f = ∏ i, f i := by
  classical
  have h1 : ∀ k, (σ k).elim 1 f = ∏ i, if σ k = some i then f i else 1 := fun k => by
    rcases σ k with _ | j
    · simp
    · simp
  simp only [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : f i = 1
  · simp [hi]
  · obtain ⟨k, hk⟩ := hf i hi
    rw [Finset.prod_eq_single k, if_pos hk]
    · intro k' _ hne
      exact if_neg fun h => hne (hσ k' k i h hk)
    · simp
end PositivityTheory.UnitarySelfGeneration.CSnc
