-- Prove2me | solution 1 for OTSensitivity.Consist.transportCost_le_liminf
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:04:50.851278+00:00
-- url     : https://prove2.me/submissions/a710483e-7a9a-4aa8-8c42-58489f2d4c0f

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_37.hex_34.Def_OTSensitivity_Consist_Setting
import Definitions.hex_c6.hex_3a.Def_OTSensitivity_Consist_Estimation

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OTSCLsc

/-- Truncated cost `min (k y y') M` as a bounded continuous `ℝ≥0`-valued function. -/
noncomputable def trunc {𝒴 : Type*} [TopologicalSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞)
    (hk : Continuous (Function.uncurry k)) (M : ℕ) : (𝒴 × 𝒴) →ᵇ NNReal :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun w => (min (k w.1 w.2) (M : ℝ≥0∞)).toNNReal, by
      have h1 : Continuous fun w : 𝒴 × 𝒴 => min (k w.1 w.2) (M : ℝ≥0∞) :=
        Continuous.min hk continuous_const
      refine ENNReal.continuousOn_toNNReal.comp_continuous h1 (fun w => ?_)
      exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)⟩
    M (by
      intro x y
      have hx : (min (k x.1 x.2) (M : ℝ≥0∞)).toNNReal ≤ (M : NNReal) := by
        have := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top M) (min_le_right (k x.1 x.2) _)
        simpa using this
      have hy : (min (k y.1 y.2) (M : ℝ≥0∞)).toNNReal ≤ (M : NNReal) := by
        have := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top M) (min_le_right (k y.1 y.2) _)
        simpa using this
      simp only [ContinuousMap.coe_mk]
      rw [NNReal.dist_eq]
      have hx' : ((min (k x.1 x.2) (M : ℝ≥0∞)).toNNReal : ℝ) ≤ M := by exact_mod_cast hx
      have hy' : ((min (k y.1 y.2) (M : ℝ≥0∞)).toNNReal : ℝ) ≤ M := by exact_mod_cast hy
      have hx0 := ((min (k x.1 x.2) (M : ℝ≥0∞)).toNNReal).2
      have hy0 := ((min (k y.1 y.2) (M : ℝ≥0∞)).toNNReal).2
      rw [abs_le]; constructor <;> linarith)

lemma trunc_coe {𝒴 : Type*} [TopologicalSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞)
    (hk : Continuous (Function.uncurry k)) (M : ℕ) (w : 𝒴 × 𝒴) :
    ((trunc k hk M w : NNReal) : ℝ≥0∞) = min (k w.1 w.2) (M : ℝ≥0∞) := by
  simp only [trunc, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk]
  exact ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))

end OTSCLsc

open OTSensitivity.Consist OTSCLsc in
theorem solution {𝒴 : Type*}
    [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴] [BorelSpace 𝒴]
    (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : Continuous (Function.uncurry k))
    (αs βs : ℕ → Measure 𝒴) [∀ N, IsProbabilityMeasure (αs N)]
    [∀ N, IsProbabilityMeasure (βs N)]
    (α β : Measure 𝒴) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (hα : WeakConv αs α) (hβ : WeakConv βs β) :
    RWPI.SqrtLasso.transportCost k α β ≤
      liminf (fun N => RWPI.SqrtLasso.transportCost k (αs N) (βs N)) atTop := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
  let As : ℕ → ProbabilityMeasure 𝒴 := fun n => ⟨αs n, inferInstance⟩
  let Bs : ℕ → ProbabilityMeasure 𝒴 := fun n => ⟨βs n, inferInstance⟩
  let A : ProbabilityMeasure 𝒴 := ⟨α, inferInstance⟩
  let B : ProbabilityMeasure 𝒴 := ⟨β, inferInstance⟩
  have hAs : Tendsto As atTop (𝓝 A) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; exact hα
  have hBs : Tendsto Bs atTop (𝓝 B) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto]; exact hβ
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hc
  obtain ⟨φ, hφmono, hφ⟩ := extraction_of_frequently_atTop hfreq
  have hex : ∀ j, ∃ π : Measure (𝒴 × 𝒴),
      (IsProbabilityMeasure π ∧ π.map Prod.fst = αs (φ j) ∧ π.map Prod.snd = βs (φ j)) ∧
        ∫⁻ w, k w.1 w.2 ∂π < c := by
    intro j
    have := hφ j
    unfold RWPI.SqrtLasso.transportCost at this
    rw [iInf_lt_iff] at this
    obtain ⟨π, hπ⟩ := this
    rw [iInf_lt_iff] at hπ
    obtain ⟨h, hh⟩ := hπ
    exact ⟨π, h, hh⟩
  choose π hπ hcost using hex
  let πP : ℕ → ProbabilityMeasure (𝒴 × 𝒴) := fun j => ⟨π j, (hπ j).1⟩
  let S : Set (ProbabilityMeasure (𝒴 × 𝒴)) := Set.range πP
  have hclA : IsCompact (closure (Set.range As)) := by
    have hK := hAs.isCompact_insert_range
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hK.isClosed)
  have hclB : IsCompact (closure (Set.range Bs)) := by
    have hK := hBs.isCompact_insert_range
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hK.isClosed)
  have hTA : IsTightMeasureSet {((μ : ProbabilityMeasure 𝒴) : Measure 𝒴) | μ ∈ Set.range As} :=
    isTightMeasureSet_of_isCompact_closure hclA
  have hTB : IsTightMeasureSet {((μ : ProbabilityMeasure 𝒴) : Measure 𝒴) | μ ∈ Set.range Bs} :=
    isTightMeasureSet_of_isCompact_closure hclB
  have hT : IsTightMeasureSet {((μ : ProbabilityMeasure (𝒴 × 𝒴)) : Measure (𝒴 × 𝒴)) | μ ∈ S} := by
    apply IsTightMeasureSet.prodMk
    · refine hTA.subset ?_
      rintro _ ⟨_, ⟨μ, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact ⟨As (φ j), ⟨φ j, rfl⟩, (hπ j).2.1.symm⟩
    · refine hTB.subset ?_
      rintro _ ⟨_, ⟨μ, ⟨j, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Bs (φ j), ⟨φ j, rfl⟩, (hπ j).2.2.symm⟩
  have hcomp : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet hT
  obtain ⟨πl, -, ψ, hψ, hlim⟩ := hcomp.tendsto_subseq (fun j => subset_closure ⟨j, rfl⟩)
  have hsub : Tendsto (φ ∘ ψ) atTop atTop := (hφmono.comp hψ).tendsto_atTop
  have hfst : (πl : Measure (𝒴 × 𝒴)).map Prod.fst = α := by
    have h1 := ((ProbabilityMeasure.continuous_map continuous_fst).tendsto πl).comp hlim
    have h2 : (fun j => ProbabilityMeasure.map ((πP ∘ ψ) j)
        continuous_fst.measurable.aemeasurable) = fun j => As (φ (ψ j)) := by
      funext j
      apply Subtype.ext
      simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
      exact (hπ (ψ j)).2.1
    have h4 : Tendsto (fun j => As (φ (ψ j))) atTop (𝓝 A) := hAs.comp hsub
    have h3 : ProbabilityMeasure.map πl continuous_fst.measurable.aemeasurable = A := by
      have h1' : Tendsto (fun j => As (φ (ψ j))) atTop
          (𝓝 (ProbabilityMeasure.map πl continuous_fst.measurable.aemeasurable)) := by
        rw [← h2]; exact h1
      exact tendsto_nhds_unique h1' h4
    have := congrArg (fun μ : ProbabilityMeasure 𝒴 => (μ : Measure 𝒴)) h3
    simpa [A, ] using this
  have hsnd : (πl : Measure (𝒴 × 𝒴)).map Prod.snd = β := by
    have h1 := ((ProbabilityMeasure.continuous_map continuous_snd).tendsto πl).comp hlim
    have h2 : (fun j => ProbabilityMeasure.map ((πP ∘ ψ) j)
        continuous_snd.measurable.aemeasurable) = fun j => Bs (φ (ψ j)) := by
      funext j
      apply Subtype.ext
      simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
      exact (hπ (ψ j)).2.2
    have h4 : Tendsto (fun j => Bs (φ (ψ j))) atTop (𝓝 B) := hBs.comp hsub
    have h3 : ProbabilityMeasure.map πl continuous_snd.measurable.aemeasurable = B := by
      have h1' : Tendsto (fun j => Bs (φ (ψ j))) atTop
          (𝓝 (ProbabilityMeasure.map πl continuous_snd.measurable.aemeasurable)) := by
        rw [← h2]; exact h1
      exact tendsto_nhds_unique h1' h4
    have := congrArg (fun μ : ProbabilityMeasure 𝒴 => (μ : Measure 𝒴)) h3
    simpa [B, ] using this
  have htr : ∀ M : ℕ, ∫⁻ w, ((trunc k hk M w : NNReal) : ℝ≥0∞) ∂(πl : Measure (𝒴 × 𝒴)) ≤ c := by
    intro M
    have h1 := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hlim) (trunc k hk M)
    refine le_of_tendsto' h1 (fun j => ?_)
    simp only [Function.comp_apply]
    refine le_trans ?_ (hcost (ψ j)).le
    show ∫⁻ w, ((trunc k hk M w : NNReal) : ℝ≥0∞) ∂(π (ψ j)) ≤ _
    refine lintegral_mono fun w => ?_
    rw [trunc_coe]
    exact min_le_left _ _
  have hcostl : ∫⁻ w, k w.1 w.2 ∂(πl : Measure (𝒴 × 𝒴)) ≤ c := by
    have hpt : ∀ w : 𝒴 × 𝒴, k w.1 w.2 = ⨆ M : ℕ, ((trunc k hk M w : NNReal) : ℝ≥0∞) := by
      intro w
      simp_rw [trunc_coe]
      rw [← inf_iSup_eq]
      simp [ENNReal.iSup_natCast]
    simp_rw [hpt]
    rw [lintegral_iSup]
    · exact iSup_le htr
    · intro M
      exact (trunc k hk M).continuous.measurable.coe_nnreal_ennreal
    · intro M N hMN w
      simp only [trunc_coe]
      exact min_le_min le_rfl (by exact_mod_cast hMN)
  unfold RWPI.SqrtLasso.transportCost
  exact (iInf₂_le (πl : Measure (𝒴 × 𝒴)) ⟨inferInstance, hfst, hsnd⟩).trans hcostl
