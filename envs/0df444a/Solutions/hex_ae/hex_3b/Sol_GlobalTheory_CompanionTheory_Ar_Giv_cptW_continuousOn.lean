-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cptW_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:24:35.84415+00:00
-- url     : https://prove2.me/submissions/6144a99d-7209-4b59-aa56-f9eacb5cd382

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_38.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_subset_target
import Theorems.hex_bd.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_subset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (A : FinHolAtlas e X) (P : ChartPartition A) (Φ : Fin e → LocPot X)
    {K U : Set X} (hKU : K ⊆ U) (j : Fin A.n)
    (hc : ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U)) :
    ContinuousOn (cptW A P Φ j) (cptSet A P K j) := by
  have hχ : ContinuousOn (fun y => P.χ j ((A.chart j).symm y)) (cptSet A P K j) :=
    ((P.smooth j) j).continuousOn.mono fun y hy => ⟨cptSet_subset_target A P K j hy, Set.mem_univ _⟩
  exact hχ.mul (hc.mono (cptSet_subset A P hKU j))
end GlobalTheory.CompanionTheory.Ar.Giv
