-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts.analyticAt_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:48:44.807443+00:00
-- url     : https://prove2.me/submissions/ea1e6c71-a892-4455-ae82-bb0df63fbae0

import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Theorems.hex_c7.hex_32.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_analyticAt
import Theorems.hex_fa.hex_83.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_tendsto_symm
import Theorems.hex_35.hex_dc.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_analyticAt_of_immersion
import Theorems.hex_36.hex_24.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_affCoord_so
import Theorems.hex_36.hex_aa.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_ne_zero_so
import Theorems.hex_a9.hex_4b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_analyticAt_affCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M Filter Topology Set
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
theorem _root_.solution {e e' : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : FinHolAtlas e X} {B : FinHolAtlas e' Y} {U : Set X} {lam : X → (Σ k, ι k) → ℂ} {V : Set Y}
    {mu : Y → (Σ k, ι k) → ℂ} {π : Y → X} {y : Y} (hl : ∀ p, A.HoloOn U fun x => lam x p) (hU : π y ∈ U)
    (hm : ∀ p, B.HoloOn V fun x => mu x p) (hV : y ∈ V) (hπ : ContinuousAt π y)
    (hnz : ∀ k, ∃ i, lam (π y) ⟨k, i⟩ ≠ 0)
    (himm : ∀ p : (k : K) → ι k, (∀ k, lam (π y) ⟨k, p k⟩ ≠ 0) → ∀ j, π y ∈ (A.chart j).source →
      (fderiv ℂ (fun w => affCoord p (lam ((A.chart j).symm w))) (A.chart j (π y))).ker = ⊥)
    (hso : ∀ᶠ w in 𝓝 y, SameOrbit (lam (π w)) (mu w)) (j : Fin B.n) (k : Fin A.n)
    (hj : y ∈ (B.chart j).source) (hk : π y ∈ (A.chart k).source) :
    AnalyticAt ℂ (A.chart k ∘ π ∘ (B.chart j).symm) (B.chart j y) := by
  choose p hp using hnz
  have e1 : (A.chart k ∘ π ∘ (B.chart j).symm) (B.chart j y) = A.chart k (π y) := by
    simp only [Function.comp_apply, (B.chart j).left_inv hj]
  have ht := tendsto_symm (B.chart j) hj
  refine analyticAt_of_immersion (f := fun w => affCoord p (lam ((A.chart k).symm w)))
    (g := fun w => affCoord p (mu ((B.chart j).symm w))) ?_ ?_ ?_ ?_ ?_
  · rw [e1]
    refine AnalyticAt.comp (g := affCoord p) (f := fun w => lam ((A.chart k).symm w))
      (analyticAt_affCoord p ?_) (analyticAt_pi_iff.mpr fun q => holo_analyticAt (hl q) k hk hU)
    rw [(A.chart k).left_inv hk]
    exact hp
  · rw [e1]
    exact himm p hp k hk
  · rw [ContinuousAt, e1]
    exact ((A.chart k).continuousAt hk).tendsto.comp (hπ.tendsto.comp ht)
  · refine AnalyticAt.comp (g := affCoord p) (f := fun w => mu ((B.chart j).symm w))
      (analyticAt_affCoord p ?_) (analyticAt_pi_iff.mpr fun q => holo_analyticAt (hm q) j hj hV)
    rw [(B.chart j).left_inv hj]
    exact fun k' => (ne_zero_so hso.self_of_nhds _).mp (hp k')
  · filter_upwards [ht.eventually hso, (hπ.tendsto.comp ht).eventually ((A.chart k).open_source.mem_nhds hk)]
      with w h1 h2
    simp only [Function.comp_apply] at h2 ⊢
    rw [(A.chart k).left_inv h2]
    exact affCoord_so h1 p
end PositivityTheory.UnitarySelfGeneration.HolomorphicMinorCharts
