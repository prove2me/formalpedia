-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.res_lift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:20.710804+00:00
-- url     : https://prove2.me/submissions/82cdb515-4c8d-47d3-9497-d930ef31f5b3

import Definitions.hex_7c.hex_7c.Def_IdentityTesting39_ExactRadius_Reservoir

open MeasureTheory
open scoped ENNReal BigOperators Nat
open ProbabilityTheory

namespace ResScratch

lemma tv_le_of_bound {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (A : Set X) (hA : MeasurableSet A) :
    |(μ A).toReal - (ν A).toReal| ≤ MarkovChainCLT.tvDist μ ν := by
  unfold MarkovChainCLT.tvDist
  refine le_csSup ⟨(μ Set.univ).toReal + (ν Set.univ).toReal, ?_⟩ ⟨A, hA, rfl⟩
  rintro r ⟨B, -, rfl⟩
  have h1 : (μ B).toReal ≤ (μ Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h2 : (ν B).toReal ≤ (ν Set.univ).toReal :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  have h3 := ENNReal.toReal_nonneg (a := μ B)
  have h4 := ENNReal.toReal_nonneg (a := ν B)
  rw [abs_le]; constructor <;> linarith

/-- Data processing for tvDist under a weighted refinement. -/
lemma tvDist_refine {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable α] [Countable β] [MeasurableSingletonClass α] [MeasurableSingletonClass β]
    (μ ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (μ' ν' : Measure α)
    (c : α → β) (wt : α → ℝ≥0∞)
    (hwt : ∀ y, ∑' x, (c ⁻¹' {y}).indicator wt x ≤ 1)
    (hμ : ∀ x, μ' {x} = μ {c x} * wt x) (hν : ∀ x, ν' {x} = ν {c x} * wt x) :
    MarkovChainCLT.tvDist μ' ν' ≤ MarkovChainCLT.tvDist μ ν := by
  -- representation of μ'(A)
  have rep : ∀ (ρ : Measure β) (ρ' : Measure α), (∀ x, ρ' {x} = ρ {c x} * wt x) →
      ∀ A : Set α, ρ' A = ∑' y, ρ {y} * ∑' b : c ⁻¹' {y}, A.indicator wt b := by
    intro ρ ρ' hρ A
    rw [← Measure.tsum_indicator_apply_singleton ρ' A (Set.to_countable A).measurableSet,
      ← ENNReal.tsum_fiberwise _ c]
    refine tsum_congr (fun y => ?_)
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr (fun b => ?_)
    have hb : c b = y := b.2
    by_cases h : (b : α) ∈ A
    · simp [Set.indicator_of_mem h, hρ, hb]
    · simp [Set.indicator_of_notMem h]
  set f : Set α → β → ℝ≥0∞ := fun A y => ∑' b : c ⁻¹' {y}, A.indicator wt b with hf
  have hf1 : ∀ A y, f A y ≤ 1 := by
    intro A y
    refine le_trans ?_ (hwt y)
    rw [← tsum_subtype]
    exact ENNReal.tsum_le_tsum (fun b => by by_cases h : (b : α) ∈ A <;> simp [h])
  have hrepμ := rep μ μ' hμ
  have hrepν := rep ν ν' hν
  -- key inequality: ρ1'(A) + ρ2(B) ≤ ρ2'(A) + ρ1(B), B = {ρ2 y < ρ1 y}
  have key : ∀ (ρ1 ρ2 : Measure β) (A : Set α),
      (∑' y, ρ1 {y} * f A y) + ρ2 {y | ρ2 {y} < ρ1 {y}} ≤
        (∑' y, ρ2 {y} * f A y) + ρ1 {y | ρ2 {y} < ρ1 {y}} := by
    intro ρ1 ρ2 A
    set B := {y | ρ2 {y} < ρ1 {y}}
    rw [← Measure.tsum_indicator_apply_singleton ρ2 B (Set.to_countable B).measurableSet,
      ← Measure.tsum_indicator_apply_singleton ρ1 B (Set.to_countable B).measurableSet,
      ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum (fun y => ?_)
    have hfy := hf1 A y
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
      have hle : ρ2 {y} ≤ ρ1 {y} := le_of_lt hy
      have e1 : ρ2 {y} = ρ2 {y} * f A y + ρ2 {y} * (1 - f A y) := by
        rw [← mul_add, add_tsub_cancel_of_le hfy, mul_one]
      have e2 : ρ1 {y} = ρ1 {y} * f A y + ρ1 {y} * (1 - f A y) := by
        rw [← mul_add, add_tsub_cancel_of_le hfy, mul_one]
      calc ρ1 {y} * f A y + ρ2 {y}
          = ρ1 {y} * f A y + (ρ2 {y} * f A y + ρ2 {y} * (1 - f A y)) := by rw [← e1]
        _ ≤ ρ1 {y} * f A y + (ρ2 {y} * f A y + ρ1 {y} * (1 - f A y)) := by gcongr
        _ = ρ2 {y} * f A y + (ρ1 {y} * f A y + ρ1 {y} * (1 - f A y)) := by ring
        _ = ρ2 {y} * f A y + ρ1 {y} := by rw [← e2]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, add_zero, add_zero]
      have hle : ρ1 {y} ≤ ρ2 {y} := not_lt.mp hy
      gcongr
  have fin : ∀ (ρ : Measure β) [IsFiniteMeasure ρ] (A : Set α), (∑' y, ρ {y} * f A y) ≠ ∞ := by
    intro ρ _ A
    refine ne_top_of_le_ne_top (measure_ne_top ρ Set.univ) ?_
    rw [← Measure.tsum_indicator_apply_singleton ρ Set.univ MeasurableSet.univ]
    refine ENNReal.tsum_le_tsum (fun y => ?_)
    simp only [Set.indicator_univ]
    calc ρ {y} * f A y ≤ ρ {y} * 1 := by gcongr; exact hf1 A y
      _ = ρ {y} := mul_one _
  have keyR : ∀ (ρ1 ρ2 : Measure β) [IsFiniteMeasure ρ1] [IsFiniteMeasure ρ2] (A : Set α),
      (∑' y, ρ1 {y} * f A y).toReal - (∑' y, ρ2 {y} * f A y).toReal ≤
        MarkovChainCLT.tvDist ρ1 ρ2 := by
    intro ρ1 ρ2 _ _ A
    have h := key ρ1 ρ2 A
    have h' := (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨fin ρ1 A, measure_ne_top _ _⟩)
      (ENNReal.add_ne_top.mpr ⟨fin ρ2 A, measure_ne_top _ _⟩)).mpr h
    rw [ENNReal.toReal_add (fin ρ1 A) (measure_ne_top _ _),
      ENNReal.toReal_add (fin ρ2 A) (measure_ne_top _ _)] at h'
    have := tv_le_of_bound ρ1 ρ2 {y | ρ2 {y} < ρ1 {y}}
      (Set.to_countable _).measurableSet
    have := le_abs_self ((ρ1 {y | ρ2 {y} < ρ1 {y}}).toReal - (ρ2 {y | ρ2 {y} < ρ1 {y}}).toReal)
    linarith
  have tvsymm : MarkovChainCLT.tvDist ν μ = MarkovChainCLT.tvDist μ ν := by
    unfold MarkovChainCLT.tvDist
    congr 1
    refine Set.ext fun r => ?_
    constructor <;> rintro ⟨A, hA, h⟩ <;> exact ⟨A, hA, h.trans (abs_sub_comm _ _)⟩
  unfold MarkovChainCLT.tvDist
  refine csSup_le ⟨_, ∅, MeasurableSet.empty, rfl⟩ ?_
  rintro r ⟨A, -, rfl⟩
  rw [hrepμ A, hrepν A, abs_le]
  have k1 := keyR μ ν A
  have k2 := keyR ν μ A
  rw [tvsymm] at k2
  unfold MarkovChainCLT.tvDist at k1 k2
  constructor <;> linarith


lemma pois_split_real {ι : Type} (R : Finset ι) (p : ι → ℝ) (hp : ∑ i ∈ R, p i = 1)
    (Λ : ℝ) (x : ι → ℕ) :
    ∏ i ∈ R, (Real.exp (-(Λ * p i)) * (Λ * p i) ^ x i / (x i)!) =
      Real.exp (-Λ) * Λ ^ (∑ i ∈ R, x i) / (∑ i ∈ R, x i)! *
        ((Nat.multinomial R x : ℝ) * ∏ i ∈ R, p i ^ x i) := by
  have hM : ((∏ i ∈ R, (x i)! : ℕ) : ℝ) * (Nat.multinomial R x : ℝ) = ((∑ i ∈ R, x i)! : ℕ) := by
    exact_mod_cast Nat.multinomial_spec R x
  have hfac : (∏ i ∈ R, ((x i)! : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => by positivity)
  have hs : ((∑ i ∈ R, x i)! : ℝ) ≠ 0 := by positivity
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
  have e1 : ∑ i ∈ R, -(Λ * p i) = -Λ := by rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hp, mul_one]
  have e2 : ∏ i ∈ R, (Λ * p i) ^ x i = Λ ^ (∑ i ∈ R, x i) * ∏ i ∈ R, p i ^ x i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ => mul_pow _ _ _)
  rw [e1, e2]
  push_cast at hM
  rw [div_eq_iff hfac]
  have hm : (Nat.multinomial R x : ℝ) ≠ 0 := by
    have := Nat.multinomial_pos R x; positivity
  rw [← hM]
  field_simp

lemma poi_meas (n : ℝ) (k : ℕ) :
    Measurable (fun t : ℝ => poissonMeasure (Real.toNNReal (n * t)) {k}) := by
  simp_rw [poissonMeasure_singleton, Real.coe_toNNReal']
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  fun_prop

lemma prod_poi_meas {κ : Type} [Fintype κ] (n : ℝ) (y : κ → ℕ) :
    Measurable (fun p : κ → ℝ => ∏ a, poissonMeasure (Real.toNNReal (n * p a)) {y a}) :=
  Finset.measurable_prod _ (fun a _ => (poi_meas n (y a)).comp (measurable_pi_apply a))

lemma mixture_singleton {κ : Type} [Fintype κ] (n : ℝ) (π : Measure (κ → ℝ)) (y : κ → ℕ) :
    IdentityTesting39.ExactRadius.poissonMixture n π {y} =
      ∫⁻ p, ∏ a, poissonMeasure (Real.toNNReal (n * p a)) {y a} ∂π := by
  unfold IdentityTesting39.ExactRadius.poissonMixture
  rw [Measure.sum_smul_dirac_singleton]

lemma experiment_singleton {κ : Type} [Fintype κ] (n : ℝ) (p : κ → ℝ) (y : κ → ℕ) :
    IdentityTesting39.ExactRadius.poissonExperiment n p {y} =
      ∏ a, poissonMeasure (Real.toNNReal (n * p a)) {y a} := by
  unfold IdentityTesting39.ExactRadius.poissonExperiment
  rw [Measure.pi_singleton]

lemma mixture_prob {κ : Type} [Fintype κ] (n : ℝ) (π : Measure (κ → ℝ)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (IdentityTesting39.ExactRadius.poissonMixture n π) := by
  constructor
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ]
  simp_rw [mixture_singleton]
  rw [← lintegral_tsum (fun y => (prod_poi_meas n y).aemeasurable)]
  have : ∀ p : κ → ℝ, ∑' y : κ → ℕ, ∏ a, poissonMeasure (Real.toNNReal (n * p a)) {y a} = 1 := by
    intro p
    simp_rw [← experiment_singleton]
    have := Measure.tsum_indicator_apply_singleton
      (IdentityTesting39.ExactRadius.poissonExperiment n p) Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ] at this
    rw [this]
    unfold IdentityTesting39.ExactRadius.poissonExperiment
    exact measure_univ
  simp_rw [this]
  simp

end ResScratch
namespace ResScratch
open IdentityTesting39.ExactRadius

def ccounts {ι : Type} (R : Finset ι) (x : ι → ℕ) : CollapsedLabels R → ℕ
  | none => ∑ i ∈ R, x i
  | some i => x i.val

noncomputable def rwt {ι : Type} (q : ι → ℝ) (R : Finset ι) (x : ι → ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Nat.multinomial R x : ℝ) * ∏ i ∈ R, (q i / ∑ j ∈ R, q j) ^ x i)

lemma split_factor {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (R : Finset ι)
    (hqnn : ∀ i, 0 ≤ q i) (hR : 0 < ∑ i ∈ R, q i) (n : ℝ) (hn : 0 ≤ n)
    (P : CollapsedLabels R → ℝ) (hP : 0 ≤ P none) (x : ι → ℕ) :
    ∏ i, poissonMeasure (Real.toNNReal (n * liftVector q R P i)) {x i} =
      (∏ a, poissonMeasure (Real.toNNReal (n * P a)) {ccounts R x a}) * rwt q R x := by
  rw [Fintype.prod_option, ← Finset.prod_mul_prod_compl R]
  have hc : ∏ a : {i // i ∉ R}, poissonMeasure (Real.toNNReal (n * P (some a))) {ccounts R x (some a)}
      = ∏ i ∈ Rᶜ, poissonMeasure (Real.toNNReal (n * liftVector q R P i)) {x i} := by
    rw [Finset.prod_subtype (Rᶜ) (p := fun i => i ∉ R) (fun i => by simp)]
    refine Finset.prod_congr rfl (fun a _ => ?_)
    simp [liftVector, a.2, ccounts]
  rw [hc]
  have hR' : ∏ i ∈ R, poissonMeasure (Real.toNNReal (n * liftVector q R P i)) {x i} =
      ENNReal.ofReal (∏ i ∈ R, (Real.exp (-((n * P none) * (q i / ∑ j ∈ R, q j))) *
        ((n * P none) * (q i / ∑ j ∈ R, q j)) ^ x i / (x i)!)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by
      have := hqnn i; have : 0 ≤ q i / ∑ j ∈ R, q j := div_nonneg this hR.le
      positivity)]
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [poissonMeasure_singleton]
    have h0 : 0 ≤ n * liftVector q R P i := by
      simp only [liftVector, hi, dif_pos]
      have := hqnn i; positivity
    rw [Real.coe_toNNReal _ h0]
    simp only [liftVector, hi, dif_pos]
    congr 2 <;> ring
  rw [hR', pois_split_real R (fun i => q i / ∑ j ∈ R, q j) (by rw [← Finset.sum_div, div_self hR.ne'])
    (n * P none) x]
  have h0 : 0 ≤ n * P none := mul_nonneg hn hP
  rw [poissonMeasure_singleton, Real.coe_toNNReal _ h0]
  rw [ENNReal.ofReal_mul (by positivity)]
  simp only [ccounts, rwt]
  ring

lemma rwt_fiber {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (R : Finset ι)
    (hqnn : ∀ i, 0 ≤ q i) (hR : 0 < ∑ i ∈ R, q i) (y : CollapsedLabels R → ℕ) :
    ∑' x, (ccounts R ⁻¹' {y}).indicator (rwt q R) x ≤ 1 := by
  classical
  set S := ∑ j ∈ R, q j
  set z : (ι → ℕ) → (ι → ℕ) := fun x i => if i ∈ R then x i else 0
  have hz : ∀ x, rwt q R (z x) = rwt q R x := by
    intro x
    have h1 : Nat.multinomial R (z x) = Nat.multinomial R x :=
      Nat.multinomial_congr (fun a ha => by simp [z, ha])
    have h2 : ∏ i ∈ R, (q i / ∑ j ∈ R, q j) ^ z x i = ∏ i ∈ R, (q i / ∑ j ∈ R, q j) ^ x i :=
      Finset.prod_congr rfl (fun a ha => by simp [z, ha])
    unfold rwt; rw [h1, h2]
  have hfull : ∑ k ∈ Finset.piAntidiag R (y none), rwt q R k = 1 := by
    unfold rwt
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by
      have : ∀ i, 0 ≤ q i / S := fun i => div_nonneg (hqnn i) hR.le
      exact mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun i _ => pow_nonneg (this i) _))]
    rw [← Finset.sum_pow_eq_sum_piAntidiag, ← Finset.sum_div, div_self hR.ne', one_pow,
      ENNReal.ofReal_one]
  refine ENNReal.summable.tsum_le_of_sum_le (fun T => ?_)
  calc ∑ x ∈ T, (ccounts R ⁻¹' {y}).indicator (rwt q R) x
      = ∑ x ∈ T.filter (fun x => ccounts R x = y), rwt q R x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        by_cases h : ccounts R x = y
        · simp [h]
        · simp [h]
    _ = ∑ x ∈ T.filter (fun x => ccounts R x = y), rwt q R (z x) := by
        simp_rw [hz]
    _ = ∑ k ∈ (T.filter (fun x => ccounts R x = y)).image z, rwt q R k := by
        rw [Finset.sum_image]
        intro x hx x' hx' hxx
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hx'
        funext i
        by_cases hi : i ∈ R
        · have := congrFun hxx i; simpa [z, hi] using this
        · have h1 := congrFun hx.2 (some ⟨i, hi⟩)
          have h2 := congrFun hx'.2 (some ⟨i, hi⟩)
          simp only [ccounts] at h1 h2
          rw [h1, h2]
    _ ≤ ∑ k ∈ Finset.piAntidiag R (y none), rwt q R k := by
        apply Finset.sum_le_sum_of_subset
        intro k hk
        simp only [Finset.mem_image, Finset.mem_filter] at hk
        obtain ⟨x, ⟨_, hx⟩, rfl⟩ := hk
        rw [Finset.mem_piAntidiag]
        refine ⟨?_, fun i hi => ?_⟩
        · have h1 := congrFun hx none
          simp only [ccounts] at h1
          rw [← h1]
          exact Finset.sum_congr rfl (fun i hi => by simp [z, hi])
        · by_contra h; exact hi (by simp [z, h])
    _ = 1 := hfull

end ResScratch

open ResScratch in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι → ℝ) (R : Finset ι) (n : ℝ)
    (hq : IdentityTesting39.ExactRadius.ProbabilityVector q) (hR : 0 < ∑ i ∈ R, q i) (hn : 0 ≤ n) :
    Measurable (IdentityTesting39.ExactRadius.liftVector q R) ∧
      (∀ P : IdentityTesting39.ExactRadius.CollapsedLabels R → ℝ,
        IdentityTesting39.ExactRadius.ProbabilityVector P →
        IdentityTesting39.ExactRadius.ProbabilityVector (IdentityTesting39.ExactRadius.liftVector q R P) ∧
        FoundationsRL.GeneralDM.totalVariationDiscrete (IdentityTesting39.ExactRadius.liftVector q R P) q =
          FoundationsRL.GeneralDM.totalVariationDiscrete P (IdentityTesting39.ExactRadius.collapsedReference q R)) ∧
      (∀ π : Measure (IdentityTesting39.ExactRadius.CollapsedLabels R → ℝ),
        IdentityTesting39.ExactRadius.NormalizedPrior π →
        IdentityTesting39.ExactRadius.NormalizedPrior (IdentityTesting39.ExactRadius.liftPrior q R π) ∧
        MarkovChainCLT.tvDist (IdentityTesting39.ExactRadius.poissonMixture n
            (IdentityTesting39.ExactRadius.liftPrior q R π))
            (IdentityTesting39.ExactRadius.poissonExperiment n q) ≤
          MarkovChainCLT.tvDist (IdentityTesting39.ExactRadius.poissonMixture n π)
            (IdentityTesting39.ExactRadius.poissonExperiment n
              (IdentityTesting39.ExactRadius.collapsedReference q R))) := by
  open IdentityTesting39.ExactRadius in
  have hqnn : ∀ i, 0 ≤ q i := fun i => hq.1 i
  have hS : (∑ i ∈ R, q i) ≠ 0 := hR.ne'
  have hsumc : ∀ f : ι → ℝ, ∑ i : {i // i ∉ R}, f i.val = ∑ i ∈ Rᶜ, f i := fun f =>
    (Finset.sum_subtype (Rᶜ) (fun i => by simp) (fun i => f i)).symm
  -- measurability
  have hmeas : Measurable (liftVector q R) := by
    rw [measurable_pi_iff]
    intro i
    by_cases hi : i ∈ R
    · simp only [liftVector, hi, dif_pos]
      exact ((measurable_pi_apply none).mul_const _).div_const _
    · simp only [liftVector, hi, dif_neg, not_false_eq_true]
      exact measurable_pi_apply _
  -- lifting probability vectors
  have hlift : ∀ P : CollapsedLabels R → ℝ, ProbabilityVector P →
      ProbabilityVector (liftVector q R P) ∧
      FoundationsRL.GeneralDM.totalVariationDiscrete (liftVector q R P) q =
        FoundationsRL.GeneralDM.totalVariationDiscrete P (collapsedReference q R) := by
    intro P hP
    have hPnn : ∀ a, 0 ≤ P a := fun a => hP.1 a
    have hRsum : ∑ i ∈ R, liftVector q R P i = P none := by
      rw [Finset.sum_congr rfl (fun i hi => show liftVector q R P i = P none * q i / ∑ j ∈ R, q j by
        simp only [liftVector, hi, dif_pos])]
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, div_self hS, mul_one]
    have hRc : ∀ f : ι → ℝ, ∑ i ∈ Rᶜ, f i = ∑ a : {i // i ∉ R}, f a.val := fun f => (hsumc f).symm
    refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · unfold liftVector
      split_ifs
      · exact div_nonneg (mul_nonneg (hPnn _) (hqnn i)) hR.le
      · exact hPnn _
    · rw [← Finset.sum_add_sum_compl R, hRsum, hRc]
      have := hP.2
      rw [Fintype.sum_option] at this
      rw [← this]
      congr 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp [liftVector, a.2]
    · unfold FoundationsRL.GeneralDM.totalVariationDiscrete
      congr 1
      rw [← Finset.sum_add_sum_compl R, hRc, Fintype.sum_option]
      congr 1
      · have e : ∀ i ∈ R, |liftVector q R P i - q i| =
            |P none - ∑ j ∈ R, q j| * (q i / ∑ j ∈ R, q j) := by
          intro i hi
          rw [show liftVector q R P i - q i = (P none - ∑ j ∈ R, q j) * (q i / ∑ j ∈ R, q j) by
            simp only [liftVector, hi, dif_pos]; field_simp]
          rw [abs_mul, abs_of_nonneg (div_nonneg (hqnn i) hR.le)]
        rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Finset.sum_div, div_self hS, mul_one]
        rfl
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        simp [liftVector, a.2, collapsedReference]
  refine ⟨hmeas, hlift, fun π hπ => ?_⟩
  have := hπ.1
  have hprior : NormalizedPrior (liftPrior q R π) := by
    refine ⟨Measure.isProbabilityMeasure_map hmeas.aemeasurable, ?_⟩
    unfold liftPrior
    refine (ae_map_iff (p := fun y => y ∈ stdSimplex ℝ ι) hmeas.aemeasurable
      (isClosed_stdSimplex ℝ ι).measurableSet).mpr ?_
    filter_upwards [hπ.2] with P hP
    exact (hlift P hP).1
  refine ⟨hprior, ?_⟩
  haveI := mixture_prob n π
  haveI : IsProbabilityMeasure (poissonExperiment n (collapsedReference q R)) := by
    unfold poissonExperiment; infer_instance
  have hQ : liftVector q R (collapsedReference q R) = q := by
    funext i
    by_cases hi : i ∈ R
    · simp only [liftVector, hi, dif_pos, collapsedReference]; field_simp
    · simp [liftVector, hi, collapsedReference]
  refine tvDist_refine _ _ _ _ (ccounts R) (rwt q R) (rwt_fiber q R hqnn hR) ?_ ?_
  · intro x
    rw [mixture_singleton, mixture_singleton]
    unfold liftPrior
    rw [lintegral_map (prod_poi_meas n x) hmeas]
    rw [← lintegral_mul_const' _ _ (show rwt q R x ≠ ⊤ from ENNReal.ofReal_ne_top)]
    apply lintegral_congr_ae
    filter_upwards [hπ.2] with P hP
    exact split_factor q R hqnn hR n hn P (hP.1 none) x
  · intro x
    rw [experiment_singleton, experiment_singleton]
    conv_lhs => rw [← hQ]
    exact split_factor q R hqnn hR n hn _ (Finset.sum_nonneg (fun i _ => hqnn i)) x
