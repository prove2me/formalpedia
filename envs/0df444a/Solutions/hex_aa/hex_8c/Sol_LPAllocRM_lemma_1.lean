-- Prove2me | solution 1 for LPAllocRM.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:43:50.864992+00:00
-- url     : https://prove2.me/submissions/99fd6619-b042-4eba-8fe0-523b55bc0397

import Mathlib
open MeasureTheory Filter Topology

namespace LPAllocRM

/-- Cutoff `g_R(x) = min 1 (max 0 (‖x‖ - R))`: `0` on the ball of radius `R`, `1` outside `R + 1`. -/
noncomputable def cutoff {n : ℕ} (R : ℝ) : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (max 0 (‖x‖ - R)), by fun_prop⟩ 1 (by
      intro x y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have h1 : 0 ≤ min 1 (max 0 (‖x‖ - R)) := le_min zero_le_one (le_max_left _ _)
      have h2 : min 1 (max 0 (‖x‖ - R)) ≤ 1 := min_le_left _ _
      have h3 : 0 ≤ min 1 (max 0 (‖y‖ - R)) := le_min zero_le_one (le_max_left _ _)
      have h4 : min 1 (max 0 (‖y‖ - R)) ≤ 1 := min_le_left _ _
      rw [abs_le]; constructor <;> linarith)

lemma cutoff_apply {n : ℕ} (R : ℝ) (x : Fin n → ℝ) :
    cutoff R x = min 1 (max 0 (‖x‖ - R)) := rfl

lemma core {n : ℕ} (ν : ℕ+ → ProbabilityMeasure (Fin n → ℝ)) (ν' : ProbabilityMeasure (Fin n → ℝ))
    (hν : Tendsto ν atTop (𝓝 ν'))
    {h : ℕ+ → (Fin n → ℝ) → ℝ} (hmeas : ∀ k, Measurable (h k))
    {hlim : (Fin n → ℝ) → ℝ} (hcont : Continuous hlim)
    (hunif : ∀ K : Set (Fin n → ℝ), IsCompact K → TendstoUniformlyOn h hlim atTop K)
    (F : ℝ → ℝ) (M : ℝ) (hM : ∀ x y, dist (F x) (F y) ≤ M) (L : NNReal) (hL : LipschitzWith L F) :
    Tendsto (fun k => ∫ x, F (h k x) ∂(ν k : Measure (Fin n → ℝ)))
      atTop (𝓝 (∫ x, F (hlim x) ∂(ν' : Measure (Fin n → ℝ)))) := by
  have hFc : Continuous F := hL.continuous
  have hM0 : 0 ≤ M := le_trans dist_nonneg (hM 0 0)
  have hbd : ∀ y, ‖F y‖ ≤ ‖F 0‖ + M := by
    intro y
    have := hM y 0
    rw [Real.dist_eq] at this
    have := abs_sub_abs_le_abs_sub (F y) (F 0)
    simp only [Real.norm_eq_abs]; linarith
  -- the bounded continuous function `F ∘ hlim`
  let G : BoundedContinuousFunction (Fin n → ℝ) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨fun x => F (hlim x), hFc.comp hcont⟩ M
      (fun x y => hM _ _)
  have hG := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) G
  -- the tail of `ν'` is small
  have htail : Tendsto (fun N : ℕ => ∫ x, cutoff (N : ℝ) x ∂(ν' : Measure (Fin n → ℝ)))
      atTop (𝓝 0) := by
    have : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂(ν' : Measure (Fin n → ℝ)) := by simp
    rw [this]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun N => ?_)
      (integrable_const _) (fun N => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact (cutoff (N : ℝ)).continuous.aestronglyMeasurable
    · rw [cutoff_apply, Real.norm_eq_abs, abs_le]
      constructor
      · linarith [le_min (zero_le_one' ℝ) (le_max_left 0 (‖x‖ - (N : ℝ)))]
      · exact min_le_left _ _
    · obtain ⟨N0, hN0⟩ := exists_nat_ge ‖x‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N0] with N hN
      have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      rw [cutoff_apply, max_eq_left (by linarith), min_eq_right zero_le_one]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := ε / (4 * (M + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.mp htail) δ hδpos).exists
  rw [Real.dist_eq, sub_zero] at hN
  have hNlt : ∫ x, cutoff (N : ℝ) x ∂(ν' : Measure (Fin n → ℝ)) < δ := (le_abs_self _).trans_lt hN
  have hcut := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) (cutoff (N : ℝ))
  set η : ℝ := ε / (4 * ((L : ℝ) + 1)) with hη
  have hηpos : 0 < η := by positivity
  have hK : IsCompact (Metric.closedBall (0 : Fin n → ℝ) ((N : ℝ) + 1)) :=
    isCompact_closedBall _ _
  have hU := (Metric.tendstoUniformlyOn_iff.mp (hunif _ hK)) η hηpos
  filter_upwards [hU, hcut.eventually_lt_const hNlt, (Metric.tendsto_nhds.mp hG) (ε / 4)
    (by positivity)] with k hk1 hk2 hk3
  rw [Real.dist_eq] at hk3 ⊢
  simp only [G, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk] at hk3
  set μk : Measure (Fin n → ℝ) := (ν k : Measure (Fin n → ℝ))
  have hint1 : Integrable (fun x => F (h k x)) μk :=
    Integrable.of_bound (hFc.comp_aestronglyMeasurable (hmeas k).aestronglyMeasurable)
      (‖F 0‖ + M) (ae_of_all _ fun x => hbd _)
  have hint2 : Integrable (fun x => F (hlim x)) μk :=
    Integrable.of_bound (hFc.comp hcont).aestronglyMeasurable (‖F 0‖ + M)
      (ae_of_all _ fun x => hbd _)
  have hintc : Integrable (fun x => cutoff (N : ℝ) x) μk :=
    (cutoff (N : ℝ)).integrable μk
  have hpt : ∀ x, ‖F (h k x) - F (hlim x)‖ ≤ (L : ℝ) * η + M * cutoff (N : ℝ) x := by
    intro x
    have hc0 : 0 ≤ cutoff (N : ℝ) x := le_min zero_le_one (le_max_left _ _)
    by_cases hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) ((N : ℝ) + 1)
    · have h1 := hk1 x hx
      have h2 : ‖F (h k x) - F (hlim x)‖ ≤ (L : ℝ) * dist (h k x) (hlim x) := by
        rw [← dist_eq_norm]; exact hL.dist_le_mul _ _
      rw [dist_comm] at h1
      have : (L : ℝ) * dist (h k x) (hlim x) ≤ (L : ℝ) * η :=
        mul_le_mul_of_nonneg_left h1.le L.2
      nlinarith
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hc1 : cutoff (N : ℝ) x = 1 := by
        rw [cutoff_apply, max_eq_right (by linarith), min_eq_left (by linarith)]
      rw [hc1, ← dist_eq_norm]
      have := hM (h k x) (hlim x)
      have : 0 ≤ (L : ℝ) * η := mul_nonneg L.2 hηpos.le
      linarith
  have hdiff : |∫ x, F (h k x) ∂μk - ∫ x, F (hlim x) ∂μk| ≤
      (L : ℝ) * η + M * ∫ x, cutoff (N : ℝ) x ∂μk := by
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    calc ‖∫ x, F (h k x) - F (hlim x) ∂μk‖
        ≤ ∫ x, ((L : ℝ) * η + M * cutoff (N : ℝ) x) ∂μk :=
          norm_integral_le_of_norm_le ((integrable_const _).add (hintc.const_mul M))
            (ae_of_all _ hpt)
      _ = (L : ℝ) * η + M * ∫ x, cutoff (N : ℝ) x ∂μk := by
          rw [integral_add (integrable_const _) (hintc.const_mul M), integral_const,
            integral_const_mul]
          simp [μk]
  have hLη : (L : ℝ) * η < ε / 4 := by
    rw [hη]
    have hL0 : (0 : ℝ) ≤ L := L.2
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hMδ : M * ∫ x, cutoff (N : ℝ) x ∂μk ≤ ε / 4 := by
    have : M * ∫ x, cutoff (N : ℝ) x ∂μk ≤ M * δ := mul_le_mul_of_nonneg_left hk2.le hM0
    refine this.trans ?_
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc |∫ x, F (h k x) ∂μk - ∫ x, F (hlim x) ∂(ν' : Measure (Fin n → ℝ))|
      ≤ |∫ x, F (h k x) ∂μk - ∫ x, F (hlim x) ∂μk|
        + |∫ x, F (hlim x) ∂μk - ∫ x, F (hlim x) ∂(ν' : Measure (Fin n → ℝ))| :=
        abs_sub_le _ _ _
    _ < ε := by linarith

end LPAllocRM

theorem solution {n : ℕ} {Ω : ℕ+ → Type*} [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ∀ k, Ω k → (Fin n → ℝ)} {X' : Ω' → (Fin n → ℝ)}
    (hX : TendstoInDistribution X atTop X' P P')
    {h : ℕ+ → (Fin n → ℝ) → ℝ} (hmeas : ∀ k, Measurable (h k))
    {hlim : (Fin n → ℝ) → ℝ} (hcont : Continuous hlim)
    (hunif : ∀ K : Set (Fin n → ℝ), IsCompact K → TendstoUniformlyOn h hlim atTop K) :
    TendstoInDistribution (fun k => h k ∘ X k) atTop (hlim ∘ X') P P' := by
  refine ⟨fun k => (hmeas k).comp_aemeasurable (hX.forall_aemeasurable k),
    hcont.measurable.comp_aemeasurable hX.aemeasurable_limit, ?_⟩
  refine tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_
  rintro F ⟨M, hM⟩ ⟨L, hL⟩
  have hFc : Continuous F := hL.continuous
  have key := LPAllocRM.core _ _ hX.tendsto hmeas hcont hunif F M hM L hL
  simp only [ProbabilityMeasure.coe_mk] at key ⊢
  convert key using 2 with k
  · rw [integral_map ((hmeas k).comp_aemeasurable (hX.forall_aemeasurable k))
        hFc.aestronglyMeasurable,
      integral_map (hX.forall_aemeasurable k)
        (hFc.comp_aestronglyMeasurable (hmeas k).aestronglyMeasurable)]
    rfl
  · rw [integral_map (hcont.measurable.comp_aemeasurable hX.aemeasurable_limit)
        hFc.aestronglyMeasurable,
      integral_map (f := fun x => F (hlim x)) hX.aemeasurable_limit (hFc.comp hcont).aestronglyMeasurable]
    rfl
