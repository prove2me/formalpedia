-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.chart_integrable_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:29:24.694972+00:00
-- url     : https://prove2.me/submissions/512d007c-c838-4b7c-bd80-8c085324a43f

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_isOpen_ov
import Theorems.hex_a2.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_restrict_target_eq
import Theorems.hex_51.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_chi_continuousOn
import Theorems.hex_00.hex_32.Thm_ReciprocityTheory_AnForm_M_map_withDensity_integrable_integral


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
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution (A : FinHolAtlas e X) (P : ChartPartition A) {U : Set X}
    (Φ : Fin e → LocPot X) (hU : IsOpen U)
    (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Uᶜ) = 0)
    (hcont : ∀ j, ContinuousOn (locDens A Φ j) (ov A U j))
    (hnn : ∀ j, ∀ y ∈ ov A U j, 0 ≤ locDens A Φ j y) (k : Fin A.n) {G : X → ℝ}
    (hG : Measurable G) :
    (Integrable G (chartMeasure A P Φ k) ↔ IntegrableOn (fun y => G ((A.chart k).symm y) *
      (P.χ k ((A.chart k).symm y) * locDens A Φ k y)) (ov A U k)) ∧
    ∫ x, G x ∂chartMeasure A P Φ k = ∫ y in ov A U k, G ((A.chart k).symm y) *
      (P.χ k ((A.chart k).symm y) * locDens A Φ k y) := by
  unfold chartMeasure
  rw [restrict_target_eq A hnull k]
  exact map_withDensity_integrable_integral (isOpen_ov A hU k)
    ((A.chart k).continuousOn_symm.mono Set.inter_subset_left)
    (((chi_continuousOn P k k).mono Set.inter_subset_left).mul (hcont k))
    (fun y hy => mul_nonneg (P.nonneg k _) (hnn k y hy)) hG
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
