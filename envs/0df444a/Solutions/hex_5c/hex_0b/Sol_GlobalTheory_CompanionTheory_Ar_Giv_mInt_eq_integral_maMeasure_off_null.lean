-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.mInt_eq_integral_maMeasure_off_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:00:22.766158+00:00
-- url     : https://prove2.me/submissions/312ece25-e5f6-4466-9d2c-0416576960db

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_locDens_chart_of_contDiffAt
import Theorems.hex_58.hex_8f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_sum_contDiffAt
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_mInt_eq_of_dens
import Theorems.hex_34.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_Giv_locDens_add_ofFun_continuousOn
import Theorems.hex_a0.hex_2b.Thm_ReciprocityTheory_AnForm_A_hessC_posSemidef_of_levi
import Theorems.hex_e7.hex_12.Thm_ReciprocityTheory_AnForm_A_maDens_nonneg_of_posSemidef
import Theorems.hex_0a.hex_27.Thm_ReciprocityTheory_AnForm_M_hessC_posSemidef_of_levi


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
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ {e : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] (A : FinHolAtlas e X) (U : Set X) (P : Fin e → LocPot X) (f : Fin e → X → ℝ) (Θ : LocPot X), IsOpen U → (∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Uᶜ) = 0) → (∀ i, IsPotential A (P i)) → IsPotential A Θ → IsPsh A Θ → (∀ i, A.SmoothOn U (f i)) → (∀ i, IsPshOn A U (P i + LocPot.ofFun (f i) + Θ)) → ∀ g : X → ℝ, ContinuousOn g U → Integrable g (maMeasure A fun i => P i + LocPot.ofFun (f i) + Θ) → MIntegrable A (fun i => P i + LocPot.ofFun (f i) + Θ) g ∧ mInt A (fun i => P i + LocPot.ofFun (f i) + Θ) g = ∫ y, g y ∂(maMeasure A fun i => P i + LocPot.ofFun (f i) + Θ) := by
  intro e X _ _ _ _ _ A U P f Θ hU hnull hP hΘ _ hf hpsh g hgc hgi
  refine MeasOff.mInt_eq_of_dens A _ hU hnull
    (fun j => locDens_add_ofFun_continuousOn A U P f Θ hU hP hΘ hf j) ?_ ?_ hgc hgi
  · intro j y hy
    refine ReciprocityTheory.AnForm.A.maDens_nonneg_of_posSemidef _ y fun i => ?_
    exact hessC_posSemidef_of_levi _ y
      (MeasOff.sum_contDiffAt A hU (hP i) hΘ (hf i) _ j hy (LocPot.mem_U _ _))
      (fun w => hpsh i _ j y ⟨hy.1, LocPot.mem_U _ _, hy.2⟩ w)
  · intro j k y hy hyk
    refine MeasOff.locDens_chart_of_contDiffAt A _ j k hy.1 hyk fun i => ?_
    have hl : (A.chart k).symm (A.chart k ((A.chart j).symm y)) = (A.chart j).symm y :=
      (A.chart k).left_inv hyk
    refine MeasOff.sum_contDiffAt A hU (hP i) hΘ (hf i) _ k
      ⟨(A.chart k).map_source hyk, ?_⟩ ?_
    · show (A.chart k).symm (A.chart k ((A.chart j).symm y)) ∈ U
      rw [hl]; exact hy.2
    · rw [hl]; exact LocPot.mem_U _ _
end GlobalTheory.CompanionTheory.Ar.Giv
