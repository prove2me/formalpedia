-- Prove2me | solution 1 for RobustTrust.bayes_optimal_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:35:36.66487+00:00
-- url     : https://prove2.me/submissions/f4fb5611-a4dc-4410-ae3b-2d81e564c937

import Mathlib
import Definitions.hex_fd.hex_1c.Def_RobustTrust_Model
import Theorems.hex_b5.hex_d9.Thm_exists_measurable_selection
open MeasureTheory ProbabilityTheory Set Metric

namespace BOExists

lemma exists_argmax_sel {Θ A : Type} [MeasurableSpace Θ] [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] (F : Θ → A → ℝ)
    (hFm : ∀ a, Measurable (fun θ => F θ a)) (hFc : ∀ θ, Continuous (F θ)) :
    ∃ g : Θ → A, Measurable g ∧ ∀ θ a, F θ a ≤ F θ (g θ) := by
  obtain ⟨Dc, hDc_count, hDc_dense⟩ := TopologicalSpace.exists_countable_dense A
  haveI : Countable Dc := hDc_count.to_subtype
  haveI : Nonempty Dc := hDc_dense.nonempty.to_subtype
  set M : Θ → ℝ := fun θ => ⨆ d : Dc, F θ d with hMdef
  have hMm : Measurable M := Measurable.iSup (fun d => hFm d)
  have hbdd : ∀ θ, BddAbove (range (F θ)) := fun θ => (isCompact_range (hFc θ)).bddAbove
  have hbddD : ∀ θ, BddAbove (range fun d : Dc => F θ d) := fun θ =>
    (hbdd θ).mono (by rintro _ ⟨d, rfl⟩; exact ⟨d, rfl⟩)
  have hle : ∀ θ a, F θ a ≤ M θ := by
    intro θ a
    have hcl : IsClosed {a | F θ a ≤ M θ} := isClosed_le (hFc θ) continuous_const
    have hsub : Dc ⊆ {a | F θ a ≤ M θ} := fun d hd => le_ciSup (hbddD θ) ⟨d, hd⟩
    have := hcl.closure_subset_iff.2 hsub
    rw [hDc_dense.closure_eq] at this
    exact this (mem_univ a)
  set Φ : Θ → Set A := fun θ => {a | M θ ≤ F θ a} with hΦ
  have hcl : ∀ θ, IsClosed (Φ θ) := fun θ => isClosed_le continuous_const (hFc θ)
  have hne : ∀ θ, (Φ θ).Nonempty := by
    intro θ
    obtain ⟨a₀, -, ha₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hFc θ).continuousOn
    exact ⟨a₀, show M θ ≤ F θ a₀ from ciSup_le (fun d => ha₀ (mem_univ _))⟩
  have hmeas : ∀ U : Set A, IsOpen U → MeasurableSet {θ | (Φ θ ∩ U).Nonempty} := by
    intro U hU
    by_cases hUc : Uᶜ = ∅
    · have : U = univ := by simpa using hUc
      subst this
      have : {θ | (Φ θ ∩ univ).Nonempty} = univ := by
        ext θ; simp only [inter_univ, mem_ofPred_eq, mem_univ, iff_true]; exact hne θ
      rw [this]; exact MeasurableSet.univ
    have hUcne : (Uᶜ).Nonempty := nonempty_iff_ne_empty.2 hUc
    set C : ℕ → Set A := fun n => {a | 1 / ((n:ℝ) + 1) ≤ infDist a Uᶜ} with hC
    have hCcl : ∀ n, IsClosed (C n) := fun n => isClosed_le continuous_const
      (continuous_infDist_pt _)
    have hUeq : U = ⋃ n, C n := by
      ext a
      simp only [mem_iUnion, hC, mem_ofPred_eq]
      constructor
      · intro ha
        have : 0 < infDist a Uᶜ := by
          rw [← infDist_pos_iff_notMem_closure hUcne, hU.isClosed_compl.closure_eq]
          exact fun h => h ha
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt this
        exact ⟨n, hn.le⟩
      · rintro ⟨n, hn⟩
        by_contra ha
        have : infDist a Uᶜ = 0 := infDist_zero_of_mem ha
        rw [this] at hn
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    have hset : {θ | (Φ θ ∩ U).Nonempty} = ⋃ n, {θ | (Φ θ ∩ C n).Nonempty} := by
      ext θ
      simp only [mem_ofPred_eq, mem_iUnion]
      rw [hUeq]
      constructor
      · rintro ⟨a, ha1, ha2⟩
        obtain ⟨n, hn⟩ := mem_iUnion.1 ha2
        exact ⟨n, a, ha1, hn⟩
      · rintro ⟨n, a, ha1, ha2⟩
        exact ⟨a, ha1, mem_iUnion.2 ⟨n, ha2⟩⟩
    rw [hset]
    refine MeasurableSet.iUnion (fun n => ?_)
    obtain ⟨t, htC, htc, htd⟩ :=
      (TopologicalSpace.IsSeparable.of_separableSpace (C n)).exists_countable_dense_subset
    have hiff : ∀ θ, (Φ θ ∩ C n).Nonempty ↔
        ∀ k : ℕ, ∃ b ∈ t, M θ - 1 / ((k:ℝ) + 1) < F θ b := by
      intro θ
      constructor
      · rintro ⟨a, ha1, ha2⟩ k
        have hopen : IsOpen {x | M θ - 1 / ((k:ℝ) + 1) < F θ x} :=
          isOpen_lt continuous_const (hFc θ)
        have hamem : a ∈ {x | M θ - 1 / ((k:ℝ) + 1) < F θ x} := by
          simp only [mem_ofPred_eq]
          have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
          have := ha1; simp only [hΦ, mem_ofPred_eq] at this; linarith
        obtain ⟨b, hb1, hb2⟩ := mem_closure_iff.1 (htd ha2) _ hopen hamem
        exact ⟨b, hb2, hb1⟩
      · intro h
        obtain ⟨b₀, hb₀, -⟩ := h 0
        have hCne : (C n).Nonempty := ⟨b₀, htC hb₀⟩
        obtain ⟨a, haC, hamax⟩ := (hCcl n).isCompact.exists_isMaxOn hCne (hFc θ).continuousOn
        refine ⟨a, ?_, haC⟩
        simp only [hΦ, mem_ofPred_eq]
        apply le_of_forall_pos_lt_add
        intro ε hε
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨b, hb, hbF⟩ := h k
        have := hamax (htC hb)
        simp only [mem_ofPred_eq] at this
        linarith
    have : {θ | (Φ θ ∩ C n).Nonempty} =
        ⋂ k : ℕ, ⋃ b ∈ t, {θ | M θ - 1 / ((k:ℝ) + 1) < F θ b} := by
      ext θ; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, exists_prop]; exact hiff θ
    rw [this]
    exact MeasurableSet.iInter (fun k => MeasurableSet.biUnion htc
      (fun b _ => measurableSet_lt (hMm.sub measurable_const) (hFm b)))
  obtain ⟨g, hg, hgΦ⟩ := exists_measurable_selection hne hcl hmeas
  exact ⟨g, hg, fun θ a => le_trans (hle θ a) (hgΦ θ)⟩

open RobustTrust

variable {Ω : Type} [Fintype Ω]

theorem main (D : DecisionProblem Ω) (hD : D.IsAdmissible) (μ : Belief Ω) :
    ∃ σ : PrivStrat D, IsBayesOptimal D μ σ := by
  obtain ⟨hne, hprob, humeas, hucont, henv⟩ := hD
  haveI := hne
  set ρ : Measure D.Θ := ∑ ω, D.f ω with hρ
  haveI : ∀ ω, IsProbabilityMeasure (D.f ω) := hprob
  haveI : IsFiniteMeasure ρ := by rw [hρ]; infer_instance
  have hac : ∀ ω, D.f ω ≪ ρ := by
    intro ω A hA
    rw [hρ, Measure.coe_finsetSum, Finset.sum_apply] at hA
    exact (Finset.sum_eq_zero_iff.1 hA) ω (Finset.mem_univ _)
  set h : Ω → D.Θ → ℝ := fun ω θ => ((D.f ω).rnDeriv ρ θ).toReal with hh
  have hhm : ∀ ω, Measurable (h ω) := fun ω => (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have humθ : ∀ a ω, Measurable (fun θ => D.u a ω θ) := fun a ω =>
    (humeas ω).comp (measurable_const.prodMk measurable_id)
  set F : D.Θ → D.A → ℝ := fun θ a => ∑ ω, μ.1 ω * (h ω θ * D.u a ω θ) with hF
  have hFm : ∀ a, Measurable (fun θ => F θ a) := fun a =>
    Finset.measurable_sum _ (fun ω _ => measurable_const.mul ((hhm ω).mul (humθ a ω)))
  have hFc : ∀ θ, Continuous (F θ) := fun θ =>
    continuous_finsetSum _ (fun ω _ => continuous_const.mul (continuous_const.mul (hucont ω θ)))
  obtain ⟨g, hg, hgmax⟩ := exists_argmax_sel F hFm hFc
  -- payoff representation
  have hubdd : ∀ ω θ, BddAbove (range fun a => |D.u a ω θ|) := fun ω θ =>
    (isCompact_range ((hucont ω θ).abs)).bddAbove
  have hub : ∀ a ω θ, |D.u a ω θ| ≤ ⨆ a, |D.u a ω θ| := fun a ω θ => le_ciSup (hubdd ω θ) a
  have hint_a : ∀ (ν : Measure D.A) [IsFiniteMeasure ν] ω θ, Integrable (fun a => D.u a ω θ) ν :=
    fun ν _ ω θ => (hucont ω θ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrep : ∀ σ : PrivStrat D,
      privPayoff D σ μ = ∫ θ, ∫ a, F θ a ∂(σ.1 θ) ∂ρ := by
    intro σ
    haveI := σ.2
    set G : Ω → D.Θ → ℝ := fun ω θ => ∫ a, D.u a ω θ ∂(σ.1 θ) with hG
    have hGm : ∀ ω, Measurable (G ω) := fun ω =>
      (StronglyMeasurable.integral_kernel_prod_right' (κ := σ.1)
        (((humeas ω).comp measurable_swap).stronglyMeasurable)).measurable
    have hGb : ∀ ω θ, |G ω θ| ≤ ⨆ a, |D.u a ω θ| := by
      intro ω θ
      have := norm_integral_le_of_norm_le_const (μ := σ.1 θ) (f := fun a => D.u a ω θ)
        (C := ⨆ a, |D.u a ω θ|) (Filter.Eventually.of_forall fun a => by
          rw [Real.norm_eq_abs]; exact hub a ω θ)
      simpa [Real.norm_eq_abs] using this
    have hGi : ∀ ω, Integrable (G ω) (D.f ω) := by
      intro ω
      refine (henv ω).mono' (hGm ω).aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs]; exact hGb ω θ
    have hGi' : ∀ ω, Integrable (fun θ => h ω θ * G ω θ) ρ := by
      intro ω
      have := (integrable_rnDeriv_smul_iff (hac ω)).2 (hGi ω)
      simpa [smul_eq_mul] using this
    have hinner : ∀ θ, ∫ a, F θ a ∂(σ.1 θ) = ∑ ω, μ.1 ω * (h ω θ * G ω θ) := by
      intro θ
      simp only [hF]
      rw [integral_finsetSum _ (fun ω _ => ((hint_a _ ω θ).const_mul _).const_mul _)]
      congr 1; funext ω
      rw [integral_const_mul, integral_const_mul]
    simp_rw [hinner]
    rw [integral_finsetSum _ (fun ω _ => (hGi' ω).const_mul _)]
    unfold privPayoff dot payoffProfile
    congr 1; funext ω
    rw [integral_const_mul]
    congr 1
    have := integral_rnDeriv_smul (hac ω) (f := G ω)
    simpa [smul_eq_mul] using this.symm
  let σs : PrivStrat D := ⟨Kernel.deterministic g hg, inferInstance⟩
  refine ⟨σs, fun σ' => ?_⟩
  rw [hrep σ', hrep σs]
  haveI := σ'.2
  -- integrability of both sides: they are finite sums of integrable functions
  have hint_side : ∀ σ : PrivStrat D, Integrable (fun θ => ∫ a, F θ a ∂(σ.1 θ)) ρ := by
    intro σ
    haveI := σ.2
    have hGm : ∀ ω, Measurable (fun θ => ∫ a, D.u a ω θ ∂(σ.1 θ)) := fun ω =>
      (StronglyMeasurable.integral_kernel_prod_right' (κ := σ.1)
        (((humeas ω).comp measurable_swap).stronglyMeasurable)).measurable
    have hGi' : ∀ ω, Integrable (fun θ => h ω θ * ∫ a, D.u a ω θ ∂(σ.1 θ)) ρ := by
      intro ω
      have hGi : Integrable (fun θ => ∫ a, D.u a ω θ ∂(σ.1 θ)) (D.f ω) := by
        refine (henv ω).mono' (hGm ω).aestronglyMeasurable
          (Filter.Eventually.of_forall fun θ => ?_)
        have := norm_integral_le_of_norm_le_const (μ := σ.1 θ) (f := fun a => D.u a ω θ)
          (C := ⨆ a, |D.u a ω θ|) (Filter.Eventually.of_forall fun a => by
            rw [Real.norm_eq_abs]; exact hub a ω θ)
        simpa using this
      have := (integrable_rnDeriv_smul_iff (hac ω)).2 hGi
      simpa [smul_eq_mul] using this
    have : (fun θ => ∫ a, F θ a ∂(σ.1 θ)) =
        fun θ => ∑ ω, μ.1 ω * (h ω θ * ∫ a, D.u a ω θ ∂(σ.1 θ)) := by
      funext θ
      simp only [hF]
      rw [integral_finsetSum _ (fun ω _ => ((hint_a _ ω θ).const_mul _).const_mul _)]
      congr 1; funext ω
      rw [integral_const_mul, integral_const_mul]
    rw [this]
    exact integrable_finsetSum _ (fun ω _ => (hGi' ω).const_mul _)
  apply integral_mono (hint_side σ') (hint_side σs)
  intro θ
  show ∫ a, F θ a ∂(σ'.1 θ) ≤ ∫ a, F θ a ∂(Kernel.deterministic g hg θ)
  rw [Kernel.deterministic_apply, integral_dirac]
  calc ∫ a, F θ a ∂(σ'.1 θ) ≤ ∫ _a, F θ (g θ) ∂(σ'.1 θ) :=
        integral_mono ((hFc θ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) (integrable_const _) (fun a => hgmax θ a)
    _ = F θ (g θ) := by simp

end BOExists

theorem solution {Ω : Type} [Fintype Ω] (D : RobustTrust.DecisionProblem Ω) (hD : D.IsAdmissible)
    (μ : RobustTrust.Belief Ω) : ∃ σ : RobustTrust.PrivStrat D, RobustTrust.IsBayesOptimal D μ σ :=
  BOExists.main D hD μ
