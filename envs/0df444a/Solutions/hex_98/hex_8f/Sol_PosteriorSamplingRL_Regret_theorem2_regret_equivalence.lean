-- Prove2me | solution 1 for PosteriorSamplingRL.Regret.theorem2_regret_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:38:56.19716+00:00
-- url     : https://prove2.me/submissions/d37ff1fc-39ed-4a8a-a503-989974de60d4

import Mathlib
import Definitions.hex_1a.hex_4a.Def_PosteriorSamplingRL_Regret_Confidence
import Theorems.hex_43.hex_e9.Thm_PosteriorSamplingRL_Regret_lemma1_posterior_sampling

open MeasureTheory ProbabilityTheory


namespace PosteriorSamplingRL.Regret.AuxLib

section basics


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

lemma meanReward_mem (F : MDPFamily S A Θ) (θ : Θ) (s : Fin S) (a : Fin A) :
    0 ≤ meanReward F θ s a ∧ meanReward F θ s a ≤ 1 := by
  have := F.ν_markov s a
  have hae : ∀ᵐ r ∂(F.ν s a θ), r ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_iff]; exact F.ν_support θ s a
  unfold meanReward
  constructor
  · exact integral_nonneg_of_ae (hae.mono fun r hr => hr.1)
  · calc ∫ r, r ∂(F.ν s a θ) ≤ ∫ _r, (1 : ℝ) ∂(F.ν s a θ) :=
          integral_mono_of_nonneg (hae.mono fun r hr => hr.1) (integrable_const _)
            (hae.mono fun r hr => hr.2)
      _ = 1 := by simp

lemma rewardAt_mem (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    0 ≤ rewardAt F θ π j s ∧ rewardAt F θ π j s ≤ 1 := by
  unfold rewardAt
  split_ifs
  · exact meanReward_mem F θ s _
  · exact ⟨le_refl _, zero_le_one⟩

lemma stepKernel_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s s' : Fin S) :
    0 ≤ stepKernel F θ π j s s' := by
  unfold stepKernel
  split_ifs
  · exact ((F.P_kernel θ) s _).1 s'
  · exact zero_le_one
  · exact le_refl _

lemma stepKernel_sum (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    ∑ s', stepKernel F θ π j s s' = 1 := by
  unfold stepKernel
  by_cases h : j < τ
  · simp only [h, dif_pos]; exact ((F.P_kernel θ) s _).2
  · simp only [h, dif_neg, not_false_eq_true]
    simp

lemma occ_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n s', 0 ≤ occ F θ π i s n s' := by
  intro n
  induction n with
  | zero => intro s'; simp only [occ]; split_ifs <;> norm_num
  | succ n ih =>
    intro s'
    simp only [occ]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x) (stepKernel_nonneg F θ π _ x s')

lemma occ_sum (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n, ∑ s', occ F θ π i s n s' = 1 := by
  intro n
  induction n with
  | zero => simp [occ]
  | succ n ih =>
    simp only [occ]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, stepKernel_sum, mul_one]
    exact ih

lemma value_nonneg (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    0 ≤ value F θ π i s := by
  unfold value stepDist
  exact Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun s' _ =>
    mul_nonneg (occ_nonneg F θ π i s _ s') (rewardAt_mem F θ π j s').1

lemma value_le (F : MDPFamily S A Θ) (θ : Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    (i ≤ τ → value F θ π i s ≤ ((τ : ℝ) - i)) ∧ value F θ π i s ≤ τ := by
  have h1 : value F θ π i s ≤ ((Finset.Ico i τ).card : ℝ) := by
    unfold value stepDist
    calc ∑ j ∈ Finset.Ico i τ, ∑ s', occ F θ π i s (j - i) s' * rewardAt F θ π j s'
        ≤ ∑ j ∈ Finset.Ico i τ, ∑ s', occ F θ π i s (j - i) s' * 1 := by
          gcongr with j _ s' _
          · exact occ_nonneg F θ π i s _ s'
          · exact (rewardAt_mem F θ π j s').2
      _ = ((Finset.Ico i τ).card : ℝ) := by
          simp_rw [mul_one, occ_sum]; simp
  rw [Nat.card_Ico] at h1
  constructor
  · intro h
    rw [Nat.cast_sub h] at h1; exact h1
  · calc value F θ π i s ≤ (((τ - i : ℕ)) : ℝ) := h1
      _ ≤ τ := by exact_mod_cast Nat.sub_le τ i

lemma dist_sum_mul_le {ρ : Fin S → ℝ} (hρ : IsDist ρ) (g : Fin S → ℝ) (c : ℝ)
    (hg : ∀ s, g s ≤ c) : ∑ s, ρ s * g s ≤ c := by
  calc ∑ s, ρ s * g s ≤ ∑ s, ρ s * c := by
        gcongr with s; exact hρ.1 s; exact hg s
    _ = c := by rw [← Finset.sum_mul, hρ.2, one_mul]

lemma dist_le_sum_mul {ρ : Fin S → ℝ} (hρ : IsDist ρ) (g : Fin S → ℝ) (c : ℝ)
    (hg : ∀ s, c ≤ g s) : c ≤ ∑ s, ρ s * g s := by
  calc c = ∑ s, ρ s * c := by rw [← Finset.sum_mul, hρ.2, one_mul]
    _ ≤ ∑ s, ρ s * g s := by
        gcongr with s; exact hρ.1 s; exact hg s

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma Δ_nonneg (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (hτ : 1 ≤ τ)
    (hsel : ∀ θ, IsOptimal F θ (sel θ)) (k : ℕ) (ω : Ω) : 0 ≤ R.Δ k ω := by
  unfold PSRLRun.Δ
  apply dist_le_sum_mul hρ
  intro s
  have := hsel (R.Mstar ω) (sel (R.Msamp k ω)) 0 (by omega) s
  linarith

lemma Δ_le (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) : R.Δ k ω ≤ τ := by
  unfold PSRLRun.Δ
  apply dist_sum_mul_le hρ
  intro s
  have h1 := (value_le F (R.Mstar ω) (sel (R.Mstar ω)) 0 s).2
  have h2 := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δtilde_le (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) :
    R.Δtilde k ω ≤ τ := by
  unfold PSRLRun.Δtilde
  apply dist_sum_mul_le hρ
  intro s
  have h1 := (value_le F (R.Msamp k ω) (sel (R.Msamp k ω)) 0 s).2
  have h2 := value_nonneg F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δtilde_ge (R : PSRLRun F ρ f sel μ) (hρ : IsDist ρ) (k : ℕ) (ω : Ω) :
    -(τ : ℝ) ≤ R.Δtilde k ω := by
  unfold PSRLRun.Δtilde
  apply dist_le_sum_mul hρ
  intro s
  have h1 := (value_le F (R.Mstar ω) (sel (R.Msamp k ω)) 0 s).2
  have h2 := value_nonneg F (R.Msamp k ω) (sel (R.Msamp k ω)) 0 s
  linarith

lemma Δ_eq_zero_of_A (R : PSRLRun F ρ f sel μ) (hA : A = 1) (k : ℕ) (ω : Ω) : R.Δ k ω = 0 := by
  subst hA
  unfold PSRLRun.Δ
  have : sel (R.Mstar ω) = sel (R.Msamp k ω) := by
    funext s j; exact Subsingleton.elim _ _
  rw [this]; simp


end basics

section meas


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

lemma measurable_meanReward (F : MDPFamily S A Θ) (s : Fin S) (a : Fin A) :
    Measurable fun θ => meanReward F θ s a := by
  unfold meanReward
  exact (StronglyMeasurable.integral_kernel (κ := F.ν s a) stronglyMeasurable_id).measurable

lemma measurable_rewardAt (F : MDPFamily S A Θ) (π : Policy S A τ) (j : ℕ) (s : Fin S) :
    Measurable fun θ => rewardAt F θ π j s := by
  unfold rewardAt
  split_ifs
  · exact measurable_meanReward F s _
  · exact measurable_const

lemma measurable_stepKernel (F : MDPFamily S A Θ) (π : Policy S A τ) (j : ℕ) (s s' : Fin S) :
    Measurable fun θ => stepKernel F θ π j s s' := by
  unfold stepKernel
  split_ifs
  · exact F.P_measurable s _ s'
  · exact measurable_const
  · exact measurable_const

lemma measurable_occ (F : MDPFamily S A Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    ∀ n s', Measurable fun θ => occ F θ π i s n s' := by
  intro n
  induction n with
  | zero => intro s'; simp only [occ]; exact measurable_const
  | succ n ih =>
    intro s'
    simp only [occ]
    exact Finset.measurable_sum _ fun x _ => (ih x).mul (measurable_stepKernel F π _ x s')

lemma measurable_value (F : MDPFamily S A Θ) (π : Policy S A τ) (i : ℕ) (s : Fin S) :
    Measurable fun θ => value F θ π i s := by
  unfold value stepDist
  exact Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s' _ =>
    (measurable_occ F π i s _ s').mul (measurable_rewardAt F π j s')

/-- Joint measurability in the parameter and the policy. -/
lemma measurable_value_pair (F : MDPFamily S A Θ) (i : ℕ) (s : Fin S) :
    Measurable fun p : Θ × Policy S A τ => value F p.1 p.2 i s :=
  measurable_from_prod_countable_left fun π => measurable_value F π i s

lemma measurable_value_comp {Ω : Type} [MeasurableSpace Ω] (F : MDPFamily S A Θ)
    {sel : Θ → Policy S A τ} (hsel : Measurable sel) {M M' : Ω → Θ} (hM : Measurable M)
    (hM' : Measurable M') (i : ℕ) (s : Fin S) :
    Measurable fun ω => value F (M ω) (sel (M' ω)) i s := by
  have h1 : Measurable fun ω => (M ω, sel (M' ω)) := hM.prodMk (hsel.comp hM')
  have h2 := (measurable_value_pair F i s).comp h1
  exact h2

lemma measurable_sel_apply {Ω : Type} [MeasurableSpace Ω] {sel : Θ → Policy S A τ}
    (hsel : Measurable sel) {M : Ω → Θ} (hM : Measurable M) {s : Ω → Fin S} (hs : Measurable s)
    (j : Fin τ) : Measurable fun ω => sel (M ω) (s ω) j := by
  have h : Measurable fun p : Policy S A τ × Fin S => p.1 p.2 j :=
    measurable_from_prod_countable_left fun y =>
      (measurable_pi_apply j).comp ((measurable_pi_apply y).comp measurable_id)
  exact h.comp ((hsel.comp hM).prodMk hs)

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_Δ (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.Δ k) := by
  unfold PSRLRun.Δ
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul
    ((measurable_value_comp F hsel R.measurable_Mstar R.measurable_Mstar 0 s).sub
      (measurable_value_comp F hsel R.measurable_Mstar (R.measurable_Msamp k) 0 s))

lemma measurable_Δtilde (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.Δtilde k) := by
  unfold PSRLRun.Δtilde
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul
    ((measurable_value_comp F hsel (R.measurable_Msamp k) (R.measurable_Msamp k) 0 s).sub
      (measurable_value_comp F hsel R.measurable_Mstar (R.measurable_Msamp k) 0 s))


end meas

section law


open PosteriorSamplingRL.Regret

variable {S A τ : ℕ} {Θ : Type} [MeasurableSpace Θ]

/-- Pull-out: `∫ Y f = ∫ Y E[f|m]` for a bounded `m`-measurable `Y`. -/
lemma integral_mul_condExp {Ω : Type} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (hm : m ≤ m0) {Y f : Ω → ℝ} (hY : StronglyMeasurable[m] Y) (c : ℝ)
    (hYb : ∀ ω, ‖Y ω‖ ≤ c) (hf : Integrable f μ) :
    ∫ ω, Y ω * f ω ∂μ = ∫ ω, Y ω * (μ[f|m]) ω ∂μ := by
  have h1 : ∫ ω, (μ[Y * f|m]) ω ∂μ = ∫ ω, (Y * f) ω ∂μ := integral_condExp hm
  rw [show (fun ω => Y ω * f ω) = Y * f from rfl, ← h1]
  apply integral_congr_ae
  exact condExp_stronglyMeasurable_mul_of_bound hm hY hf c (ae_of_all _ hYb)

variable {F : MDPFamily S A Θ} {ρ : Fin S → ℝ} {f : Measure Θ} {sel : Θ → Policy S A τ}
  {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_hist (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    Measurable (R.hist k) := by
  unfold PSRLRun.hist histOf
  apply measurable_pi_lambda
  intro l
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact measurable_pi_lambda _ fun j => R.measurable_st l j
  · exact measurable_pi_lambda _ fun j =>
      measurable_sel_apply hsel (R.measurable_Msamp l) (R.measurable_st l j.castSucc) j
  · exact measurable_pi_lambda _ fun j => R.measurable_rw l j

lemma histSigma_le_before (R : PSRLRun F ρ f sel μ) (k : ℕ) :
    R.histSigma k ≤ beforeSigma sel R.Mstar R.Msamp R.st R.rw k := le_sup_right

lemma before_le (R : PSRLRun F ρ f sel μ) (hsel : Measurable sel) (k : ℕ) :
    beforeSigma sel R.Mstar R.Msamp R.st R.rw k ≤ ‹MeasurableSpace Ω› := by
  refine sup_le (sup_le (R.measurable_Mstar.comap_le) ?_) (measurable_hist R hsel k).comap_le
  exact iSup₂_le fun l _ => (R.measurable_Msamp l).comap_le

lemma integrable_indicator_one {s : Set Ω} [IsFiniteMeasure μ] (hs : MeasurableSet s) :
    Integrable (s.indicator fun _ => (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hs

/-- Rectangles: `P(M_k ∈ B, H_{t_k} ∈ C) = P(M* ∈ B, H_{t_k} ∈ C)`. -/
lemma rect_eq (R : PSRLRun F ρ f sel μ) [IsProbabilityMeasure μ] (hsel : Measurable sel) (k : ℕ)
    {B : Set Θ} (hB : MeasurableSet B) {C : Set (Hist S A τ k)} (hC : MeasurableSet C) :
    μ ((fun ω => (R.Msamp k ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
      = μ ((fun ω => (R.Mstar ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
  have hH := measurable_hist R hsel k
  set Y : Ω → ℝ := (R.hist k ⁻¹' C).indicator fun _ => (1 : ℝ) with hYdef
  have hYm : StronglyMeasurable[R.histSigma k] Y := by
    apply StronglyMeasurable.indicator stronglyMeasurable_const
    exact ⟨C, hC, rfl⟩
  have hYb : ∀ ω, ‖Y ω‖ ≤ 1 := by
    intro ω; simp only [hYdef, Set.indicator]; split_ifs <;> simp
  have hMs : MeasurableSet (R.Msamp k ⁻¹' B) := R.measurable_Msamp k hB
  have hMst : MeasurableSet (R.Mstar ⁻¹' B) := R.measurable_Mstar hB
  have e1 : ∀ (M : Ω → Θ), MeasurableSet (M ⁻¹' B) →
      μ.real ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
        = ∫ ω, Y ω * (M ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ := by
    intro M hM
    have : (fun ω => Y ω * (M ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω)
        = ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C)).indicator (fun _ => (1 : ℝ)) := by
      funext ω; simp only [hYdef, Set.indicator, Set.mem_preimage, Set.mem_prod]
      split_ifs <;> simp_all
    have hmeas : MeasurableSet ((fun ω => (M ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
      rw [Set.mk_preimage_prod]; exact hM.inter (hH hC)
    rw [this, integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]
  have hbefore := before_le R hsel k
  have hYm' : StronglyMeasurable[beforeSigma sel R.Mstar R.Msamp R.st R.rw k] Y :=
    hYm.mono (histSigma_le_before R k)
  have step1 := integral_mul_condExp hbefore hYm' 1 hYb (integrable_indicator_one (μ := μ) hMs)
  have step2 := integral_mul_condExp (hH.comap_le) hYm 1 hYb (integrable_indicator_one (μ := μ) hMst)
  have hps := R.post_sample k B hB
  have eqv : ∫ ω, Y ω * (μ[(R.Msamp k ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
        beforeSigma sel R.Mstar R.Msamp R.st R.rw k]) ω ∂μ
      = ∫ ω, Y ω * (μ[(R.Mstar ⁻¹' B).indicator (fun _ => (1 : ℝ)) | R.histSigma k]) ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hps] with ω hω
    rw [hω]; rfl
  have hreal : μ.real ((fun ω => (R.Msamp k ω, R.hist k ω)) ⁻¹' (B ×ˢ C))
      = μ.real ((fun ω => (R.Mstar ω, R.hist k ω)) ⁻¹' (B ×ˢ C)) := by
    rw [e1 _ hMs, e1 _ hMst, step1, eqv, ← step2]
  simpa [measureReal_def, ENNReal.toReal_eq_toReal_iff, measure_ne_top] using hreal

/-- The joint law of `(M_k, H_{t_k})` equals that of `(M*, H_{t_k})`. -/
lemma law_eq (R : PSRLRun F ρ f sel μ) [IsProbabilityMeasure μ] (hsel : Measurable sel) (k : ℕ) :
    μ.map (fun ω => (R.Msamp k ω, R.hist k ω)) = μ.map (fun ω => (R.Mstar ω, R.hist k ω)) := by
  have hH := measurable_hist R hsel k
  have m1 : Measurable fun ω => (R.Msamp k ω, R.hist k ω) := (R.measurable_Msamp k).prodMk hH
  have m2 : Measurable fun ω => (R.Mstar ω, R.hist k ω) := R.measurable_Mstar.prodMk hH
  have : IsProbabilityMeasure (μ.map fun ω => (R.Msamp k ω, R.hist k ω)) :=
    Measure.isProbabilityMeasure_map m1.aemeasurable
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨B, hB, C, hC, rfl⟩
    rw [Measure.map_apply m1 (hB.prod hC), Measure.map_apply m2 (hB.prod hC)]
    exact rect_eq R hsel k hB hC
  · rw [Measure.map_apply m1 MeasurableSet.univ, Measure.map_apply m2 MeasurableSet.univ]
    simp


end law

end PosteriorSamplingRL.Regret.AuxLib

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.AuxLib

theorem solution (S A τ : ℕ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hτ : 1 ≤ τ)
    (Θ : Type) [MeasurableSpace Θ] (F : MDPFamily S A Θ) (ρ : Fin S → ℝ) (hρ : IsDist ρ)
    (f : Measure Θ) (sel : Θ → Policy S A τ) (hsel : ∀ θ, IsOptimal F θ (sel θ))
    (hsel_meas : Measurable sel)
    (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (R : PSRLRun F ρ f sel μ) (m : ℕ) :
    ∫ ω, ∑ k ∈ Finset.range m, R.Δ k ω ∂μ = ∫ ω, ∑ k ∈ Finset.range m, R.Δtilde k ω ∂μ := by
  -- `G θ = ∑ ρ(s) V^θ_{µ^θ,1}(s)`
  set G : Θ → ℝ := fun θ => ∑ s, ρ s * value F θ (sel θ) 0 s with hG
  have hGm : Measurable G := Finset.measurable_sum _ fun s _ => measurable_const.mul
    (measurable_value_comp F hsel_meas measurable_id measurable_id 0 s)
  have hGb : ∀ θ, |G θ| ≤ τ := by
    intro θ
    rw [abs_le]; constructor
    · have := dist_le_sum_mul hρ (fun s => value F θ (sel θ) 0 s) 0
        (fun s => value_nonneg F θ (sel θ) 0 s)
      have : (0 : ℝ) ≤ τ := by positivity
      linarith
    · exact dist_sum_mul_le hρ _ _ (fun s => (value_le F θ (sel θ) 0 s).2)
  have hint_comp : ∀ (M : Ω → Θ), Measurable M → Integrable (fun ω => G (M ω)) μ := by
    intro M hM
    exact Integrable.of_bound (C := τ) (hGm.comp hM).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hGb _)
  have hΔint : ∀ k, Integrable (R.Δ k) μ := by
    intro k
    refine Integrable.of_bound (C := τ) (measurable_Δ R hsel_meas k).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      have := Δ_nonneg R hρ hτ hsel k ω
      exact ⟨by linarith, Δ_le R hρ k ω⟩
  have hΔtint : ∀ k, Integrable (R.Δtilde k) μ := by
    intro k
    refine Integrable.of_bound (C := τ) (measurable_Δtilde R hsel_meas k).aestronglyMeasurable ?_
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨Δtilde_ge R hρ k ω, Δtilde_le R hρ k ω⟩
  have hdiff : ∀ k ω, R.Δ k ω = R.Δtilde k ω + (G (R.Mstar ω) - G (R.Msamp k ω)) := by
    intro k ω
    simp only [PSRLRun.Δ, PSRLRun.Δtilde, hG]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro s _; ring
  have hEq : ∀ k, ∫ ω, G (R.Mstar ω) ∂μ = ∫ ω, G (R.Msamp k ω) ∂μ := by
    intro k
    have hl := lemma1_posterior_sampling S A τ hS hA hτ Θ F ρ hρ f sel hsel hsel_meas Ω μ R k
      (fun x => G x.1) (hGm.comp measurable_fst) ⟨τ, fun x => hGb x.1⟩
    have hm : R.histSigma k ≤ ‹MeasurableSpace Ω› := (measurable_hist R hsel_meas k).comap_le
    have e1 := integral_condExp (μ := μ) hm (f := fun ω => G (R.Mstar ω))
    have e2 := integral_condExp (μ := μ) hm (f := fun ω => G (R.Msamp k ω))
    rw [← e1, ← e2]
    exact integral_congr_ae hl
  rw [integral_finsetSum _ fun k _ => hΔint k, integral_finsetSum _ fun k _ => hΔtint k]
  apply Finset.sum_congr rfl
  intro k _
  simp_rw [hdiff k]
  have i1 : Integrable (fun a => G (R.Mstar a) - G (R.Msamp k a)) μ :=
    (hint_comp _ R.measurable_Mstar).sub (hint_comp _ (R.measurable_Msamp k))
  rw [integral_add (hΔtint k) i1, integral_sub (hint_comp _ R.measurable_Mstar)
    (hint_comp _ (R.measurable_Msamp k)), hEq k]
  ring
