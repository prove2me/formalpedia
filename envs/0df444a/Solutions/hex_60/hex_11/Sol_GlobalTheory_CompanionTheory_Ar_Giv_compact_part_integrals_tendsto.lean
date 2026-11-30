-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.compact_part_integrals_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:24:00.143134+00:00
-- url     : https://prove2.me/submissions/c655e95b-7e08-4cf6-8942-e8675e8f3938

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_29.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_compact
import Theorems.hex_bd.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_subset
import Theorems.hex_3f.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_ind
import Theorems.hex_ad.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_chart_tendsto
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution :
    ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
      [BorelSpace X] (A : FinHolAtlas e X) (U : Set X) (Φ : Fin e → LocPot X)
      (ΦT : ℝ → Fin e → LocPot X), IsOpen U →
      (∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U)) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, IsPotential A (ΦT t i)) →
      (∀ j, ∀ K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' U, IsCompact K →
        TendstoUniformlyOn (fun t => locDens A (ΦT t) j) (locDens A Φ j) (𝓝[>] 0) K) →
      ∀ (g : X → ℝ) (gT : ℝ → X → ℝ), (∀ t, ContinuousOn (gT t) U) →
        TendstoLocallyUniformlyOn gT g (𝓝[>] 0) U →
        ∀ K E : Set X, IsCompact K → K ⊆ U → MeasurableSet E → E ⊆ K →
          maMeasure A Φ K < ⊤ ∧ IntegrableOn g K (maMeasure A Φ) ∧
            Tendsto (fun t => ∫ y in E, gT t y ∂maMeasure A (ΦT t)) (𝓝[>] 0)
              (𝓝 (∫ y in E, g y ∂maMeasure A Φ)) := by
  intro e X _ _ _ _ _ A U Φ ΦT hU hc hpot hunif g gT hgT hlim K E hK hKU hE hEK
  have hne : Nonempty (ChartPartition A) := existsPartition A
  have hKc : IsClosed K := hK.isClosed
  have hKm : MeasurableSet K := hKc.measurableSet
  have hgc : ContinuousOn g U := hlim.continuousOn (Eventually.of_forall hgT).frequently
  have hgU : TendstoUniformlyOn gT g (𝓝[>] 0) K :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1 (hlim.mono hKU)
  have c1 := cpt_ind A hne Φ hU hK hKU hc hKm subset_rfl (f := fun _ => (1 : ℝ)) continuousOn_const
  have c2 := cpt_ind A hne Φ hU hK hKU hc hKm subset_rfl hgc
  have c3 := cpt_ind A hne Φ hU hK hKU hc hE hEK hgc
  refine ⟨?_, (integrable_indicator_iff hKm).1 c2.1, ?_⟩
  · have h := (integrable_indicator_iff hKm).1 c1.1
    exact ((integrableOn_const_iff (by simp)).1 h).resolve_left (by simp)
  · rw [c3.2]
    refine Tendsto.congr' ?_ (tendsto_finset_sum _ fun j _ =>
      cpt_chart_tendsto A hne.some Φ ΦT hU hK hKc hKU j (hc j) hpot
        (hunif j _ (cptSet_subset A hne.some hKU j) (cptSet_compact A hne.some hKc j))
        hgT hgc hgU hE hEK)
    filter_upwards [hpot] with t ht
    exact (cpt_ind A hne (ΦT t) hU hK hKU
      (fun j => (locDensCont A _ ht j).mono Set.inter_subset_left) hE hEK (hgT t)).2.symm
end GlobalTheory.CompanionTheory.Ar.Giv
