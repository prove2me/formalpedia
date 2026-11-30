-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cpt_maMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:58:59.163824+00:00
-- url     : https://prove2.me/submissions/2569286b-ace7-4b0d-9d4d-22fab34574cf

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_37.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_chartMeasure
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_integrableOn
import Theorems.hex_21.hex_25.Thm_ReciprocityTheory_AnForm_M_maMeasure_eq_sum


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
variable [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution [CompactSpace X] (A : FinHolAtlas e X) (hne : Nonempty (ChartPartition A))
    (Φ : Fin e → LocPot X) {K U : Set X} (hK : IsClosed K) (hKU : K ⊆ U)
    (hc : ∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {G : X → ℝ} (hG : Measurable G) (hGK : ∀ x, x ∉ K → G x = 0) {B : ℝ}
    (hB : ∀ x ∈ K, |G x| ≤ B) :
    Integrable G (maMeasure A Φ) ∧ ∫ x, G x ∂maMeasure A Φ =
      ∑ j, ∫ y in cptSet A hne.some K j,
        G ((A.chart j).symm y) * max (cptW A hne.some Φ j y) 0 := by
  have hint : ∀ j, Integrable G (chartMeasure A hne.some Φ j) := fun j =>
    (cpt_chartMeasure A hne.some Φ hK hKU j (hc j) hG hGK).1.2
      (cpt_integrableOn A hne.some Φ hK hKU j (hc j) hG hB)
  rw [maMeasure_eq_sum A Φ hne]
  refine ⟨integrable_finset_sum_measure.2 fun j _ => hint j, ?_⟩
  rw [integral_finset_sum_measure fun j _ => hint j]
  exact Finset.sum_congr rfl fun j _ => (cpt_chartMeasure A hne.some Φ hK hKU j (hc j) hG hGK).2
end GlobalTheory.CompanionTheory.Ar.Giv
