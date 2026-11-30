-- Prove2me | solution 1 for MaxSpectralRisk.Duality.Supplement.proposition_8
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:40.28274+00:00
-- url     : https://prove2.me/submissions/3718bd0c-a81a-4e6a-b3a8-4bdac1570ca5

import Mathlib
import Definitions.hex_ac.hex_dd.Def_MaxSpectralRisk_Duality_Supplement_Correspondence
import Definitions.hex_ac.hex_7d.Def_MaxSpectralRisk_Duality_Supplement_Envelope

open MaxSpectralRisk
open MaxSpectralRisk.Duality
open MaxSpectralRisk.Duality.Supplement

open MeasureTheory Filter Topology

/-- Proposition 8, p. 16: upper hemicontinuity on all probability laws. -/
theorem solution {W : Type*} [TopologicalSpace W] [PolishSpace W]
    [MeasurableSpace W] [BorelSpace W]
    (α : ℝ) (hα : 0 < α ∧ α < 1) :
    CoupledLearning.IsUHC Set.univ (Galpha (W := W) α) := by
      classical
      letI : TopologicalSpace.UpgradedIsCompletelyMetrizableSpace W :=
        TopologicalSpace.upgradeIsCompletelyMetrizable W
      set c : ENNReal := ENNReal.ofReal ((1 - α)⁻¹) with hc
      have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
      have hc0 : c ≠ 0 := by
        rw [hc, Ne, ENNReal.ofReal_eq_zero, not_le]
        have : 0 < 1 - α := by linarith [hα.2]
        positivity
      have key : ∀ (πs Θs : ℕ → ProbabilityMeasure W) (π Θ : ProbabilityMeasure W),
          Tendsto πs atTop (𝓝 π) → Tendsto Θs atTop (𝓝 Θ) →
          (∀ n, Θs n ∈ Galpha α (πs n)) → Θ ∈ Galpha α π := by
        intro πs Θs π Θ hπ hΘ hmem
        have hint : ∀ f : BoundedContinuousFunction W NNReal,
            ∫⁻ ω, (f ω : ENNReal) ∂(Θ : Measure W) ≤ c * ∫⁻ ω, (f ω : ENNReal) ∂(π : Measure W) := by
          intro f
          have h1 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hΘ) f
          have h2 := ENNReal.Tendsto.const_mul
            ((ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hπ) f) (Or.inr hc_top)
          refine le_of_tendsto_of_tendsto' h1 h2 (fun n => ?_)
          calc ∫⁻ ω, (f ω : ENNReal) ∂(Θs n : Measure W)
              ≤ ∫⁻ ω, (f ω : ENNReal) ∂(c • (πs n : Measure W)) := lintegral_mono' (hmem n) le_rfl
            _ = c * ∫⁻ ω, (f ω : ENNReal) ∂(πs n : Measure W) := lintegral_smul_measure _ _
        have hclosed : ∀ F : Set W, IsClosed F → (Θ : Measure W) F ≤ c * (π : Measure W) F := by
          intro F hF
          have δpos : ∀ n : ℕ, (0:ℝ) < 1 / ((n:ℝ) + 1) := fun n => Nat.one_div_pos_of_nat
          have δlim : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed (Θ : Measure W) hF δpos δlim
          have h2 := ENNReal.Tendsto.const_mul
            (tendsto_lintegral_thickenedIndicator_of_isClosed (π : Measure W) hF δpos δlim)
            (Or.inr hc_top)
          exact le_of_tendsto_of_tendsto' h1 h2 (fun n => hint _)
        show (Θ : Measure W) ≤ c • (π : Measure W)
        refine Measure.le_iff.2 (fun A hA => ?_)
        rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top _ _)]
        refine iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => ?_
        refine (hclosed K hK).trans ?_
        rw [Measure.smul_apply, smul_eq_mul]
        gcongr
      intro π _ V hV hsub
      rw [nhdsWithin_univ]
      by_contra hcon
      rw [Filter.not_eventually] at hcon
      obtain ⟨πs, hπs, hbad⟩ := Filter.exists_seq_forall_of_frequently hcon
      choose Θs hΘG hΘV using fun n => Set.not_subset.1 (hbad n)
      have hK : IsCompact (insert π (Set.range πs)) := hπs.isCompact_insert_range
      have hT1 : IsTightMeasureSet
          {x | ∃ μ ∈ insert π (Set.range πs), (μ : Measure W) = x} :=
        isTightMeasureSet_of_isCompact_closure (by rw [hK.isClosed.closure_eq]; exact hK)
      have hT2 : IsTightMeasureSet {x | ∃ μ ∈ Set.range Θs, (μ : Measure W) = x} := by
        rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at hT1 ⊢
        intro ε hε
        obtain ⟨K, hKc, hKμ⟩ := hT1 (ε / c) (ENNReal.div_pos hε.ne' hc_top)
        refine ⟨K, hKc, ?_⟩
        rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
        calc (Θs n : Measure W) Kᶜ ≤ (c • (πs n : Measure W)) Kᶜ := hΘG n Kᶜ
          _ = c * (πs n : Measure W) Kᶜ := by rw [Measure.smul_apply, smul_eq_mul]
          _ ≤ c * (ε / c) := by
              gcongr
              exact hKμ _ ⟨πs n, Set.mem_insert_of_mem _ ⟨n, rfl⟩, rfl⟩
          _ ≤ ε := ENNReal.mul_div_le
      have hcomp := isCompact_closure_of_isTightMeasureSet hT2
      obtain ⟨Θ, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (fun n => subset_closure ⟨n, rfl⟩)
      have hΘG' : Θ ∈ Galpha α π :=
        key (πs ∘ φ) (Θs ∘ φ) π Θ (hπs.comp hφ.tendsto_atTop) hlim (fun n => hΘG (φ n))
      have hΘV' : Θ ∉ V :=
        hV.isClosed_compl.mem_of_tendsto hlim (Eventually.of_forall fun n => hΘV (φ n))
      exact hΘV' (hsub hΘG')
