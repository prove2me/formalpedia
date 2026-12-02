-- Prove2me | solution 1 for GMCPBandit.Regret.random_sample_concentration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:19:59.853427+00:00
-- url     : https://prove2.me/submissions/f8a413db-6477-4288-98a4-81aeffefc62c

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm
import Theorems.hex_d8.hex_bc.Thm_GMCPBandit_Regret_sparse_chernoff
import Theorems.hex_e0.hex_f0.Thm_GMCPBandit_Regret_integral_XR_eq

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma rsc_prob_explore {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hVA : IsExplorationCoins P V A) (k : Fin K) (t : ℕ)
    (ht : 1 ≤ t) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    P (V t ⁻¹' Set.Iic c ∩ A t ⁻¹' {k}) = ENNReal.ofReal c * (K : ENNReal)⁻¹ := by
  rw [(hVA.indep_V_A t ht).measure_inter_preimage_eq_mul _ _
    measurableSet_Iic (measurableSet_singleton k)]
  congr 1
  · rw [← Measure.map_apply (hVA.measurable_V t ht) measurableSet_Iic,
      hVA.law_V t ht, Measure.restrict_apply measurableSet_Iic]
    have : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hc1⟩
    rw [this, Real.volume_Icc, sub_zero]
  · exact hVA.law_A t ht k

private lemma rsc_sum_range_eq_Icc (f : ℕ → ℝ) (T : ℕ) :
    ∑ j ∈ Finset.range T, f (j + 1) = ∑ t ∈ Finset.Icc 1 T, f t := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] {d K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒳 : Set (Fin d → ℝ)) (PX : Measure (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (Rmax : ℝ) (X : ℕ → Ω → Fin d → ℝ)
    (R : ℕ → Ω → Fin K → ℝ) (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hglm : IsGLMFamily ν g Rmax) (hprim : IsPrimitives P 𝒳 PX ν g β Rmax X R V A)
    (k : Fin K) (t0 : ℝ) (ht0 : 0 < t0) (φ : (Fin d → ℝ) × ℝ → ℝ) (hφ : Measurable φ) (M : ℝ)
    (hM0 : 0 < M) (hM : ∀ p, |φ p| ≤ M) (T : ℕ) (m : ℝ)
    (hm : ∑ s ∈ Finset.Icc 1 T, min 1 (t0 / s) / K ≤ m) (τ : ℝ) (hτ : 0 < τ)
    (hτm : τ ≤ 4 * m * M) :
    P.real {ω | τ ≤ |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        (φ (X s ω, R s ω k) - ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX)|} ≤
      2 * Real.exp (-(τ ^ 2 / (16 * m * M ^ 2))) := by
  classical
  set c := ∫ x, (∫ r, φ (x, r) * g r (x ⬝ᵥ β k) ∂ν) ∂PX with hc
  -- the indicator of exploring decision k at time j+1
  set ζ : ℕ → Ω → ℝ := fun j ω =>
    if V (j + 1) ω ≤ min 1 (t0 / ((j + 1 : ℕ) : ℝ)) ∧ A (j + 1) ω = k then 1 else 0 with hζ
  set Y : ℕ → Ω → ℝ := fun j ω => ζ j ω * (φ (X (j + 1) ω, R (j + 1) ω k) - c) with hY
  have hsum : ∀ ω, ∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
      (φ (X s ω, R s ω k) - c) = ∑ j ∈ Finset.range T, Y j ω := by
    intro ω
    unfold randomSet
    rw [Finset.sum_filter, ← rsc_sum_range_eq_Icc]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [hY, hζ, explore, ite_mul, one_mul, zero_mul]
    exact if_congr Iff.rfl rfl rfl
  -- measurability of time-j tuple functions
  set F : ℕ → (Fin d → ℝ) × (Fin K → ℝ) × ℝ × Fin K → ℝ := fun j q =>
    (if q.2.2.1 ≤ min 1 (t0 / ((j + 1 : ℕ) : ℝ)) ∧ q.2.2.2 = k then 1 else 0) *
      (φ (q.1, q.2.1 k) - c) with hF
  have hFm : ∀ j, Measurable (F j) := by
    intro j
    refine Measurable.mul ?_ ?_
    · refine Measurable.ite ?_ measurable_const measurable_const
      exact ((measurable_fst.comp (measurable_snd.comp measurable_snd)) measurableSet_Iic).inter
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton k))
    · exact (hφ.comp (measurable_fst.prodMk
        ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd)))).sub measurable_const
  have hYF : ∀ j, Y j = F j ∘ (fun ω => (X (j + 1) ω, R (j + 1) ω, V (j + 1) ω, A (j + 1) ω)) := by
    intro j; funext ω; simp [hY, hζ, hF]
  have hind : iIndepFun Y P := by
    have := hprim.iIndep_time.comp F hFm
    convert this using 1
    funext j; exact hYF j
  have htup : ∀ j, Measurable (fun ω => (X (j + 1) ω, R (j + 1) ω, V (j + 1) ω, A (j + 1) ω)) :=
    fun j => (hprim.measurable_X (j + 1) (by omega)).prodMk ((hprim.measurable_R (j + 1) (by omega)).prodMk
      ((hprim.coins.measurable_V (j + 1) (by omega)).prodMk (hprim.coins.measurable_A (j + 1) (by omega))))
  have hYm : ∀ j, Measurable (Y j) := fun j => by rw [hYF j]; exact (hFm j).comp (htup j)
  -- c = E φ(X_t, R_t k)
  have hEφ : ∀ j, ∫ ω, φ (X (j + 1) ω, R (j + 1) ω k) ∂P = c :=
    fun j => integral_XR_eq P 𝒳 PX ν g β Rmax X R V A hglm hprim (j + 1) (by omega) k φ hφ M hM
  have hcM : |c| ≤ M := by
    rw [← hEφ 0]
    calc |∫ ω, φ (X (0 + 1) ω, R (0 + 1) ω k) ∂P| ≤ ∫ ω, |φ (X (0 + 1) ω, R (0 + 1) ω k)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ω, M ∂P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
          (integrable_const M) (Filter.Eventually.of_forall fun ω => hM _)
      _ = M := by simp
  have hYbd : ∀ j ω, |Y j ω| ≤ 2 * M := by
    intro j ω
    simp only [hY, hζ]
    split_ifs
    · rw [one_mul]
      calc |φ (X (j + 1) ω, R (j + 1) ω k) - c| ≤ |φ (X (j + 1) ω, R (j + 1) ω k)| + |c| :=
            abs_sub _ _
        _ ≤ M + M := add_le_add (hM _) hcM
        _ = 2 * M := by ring
    · simp; linarith
  have hYmean : ∀ j, ∫ ω, Y j ω ∂P = 0 := by
    intro j
    have hXRm : Measurable (fun ω => (X (j + 1) ω, R (j + 1) ω)) :=
      (hprim.measurable_X (j + 1) (by omega)).prodMk (hprim.measurable_R (j + 1) (by omega))
    have hVAm : Measurable (fun ω => (V (j + 1) ω, A (j + 1) ω)) :=
      (hprim.coins.measurable_V (j + 1) (by omega)).prodMk (hprim.coins.measurable_A (j + 1) (by omega))
    have hf : Measurable (fun q : (Fin d → ℝ) × (Fin K → ℝ) => φ (q.1, q.2 k) - c) :=
      (hφ.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd))).sub
        measurable_const
    have hh : Measurable (fun q : ℝ × Fin K =>
        if q.1 ≤ min 1 (t0 / ((j + 1 : ℕ) : ℝ)) ∧ q.2 = k then (1 : ℝ) else 0) := by
      refine Measurable.ite ?_ measurable_const measurable_const
      exact (measurable_fst measurableSet_Iic).inter (measurable_snd (measurableSet_singleton k))
    have := (hprim.indep_XR_VA (j + 1) (by omega)).integral_fun_comp_mul_comp hXRm.aemeasurable
      hVAm.aemeasurable hf.aestronglyMeasurable hh.aestronglyMeasurable
    have e : ∀ ω, Y j ω = (φ (X (j + 1) ω, R (j + 1) ω k) - c) *
        (if V (j + 1) ω ≤ min 1 (t0 / ((j + 1 : ℕ) : ℝ)) ∧ A (j + 1) ω = k then (1 : ℝ) else 0) := by
      intro ω; simp only [hY, hζ]; ring
    simp_rw [e]
    rw [this]
    have hint : Integrable (fun ω => φ (X (j + 1) ω, R (j + 1) ω k)) P :=
      Integrable.of_bound ((hφ.comp (hXRm.fst.prodMk ((measurable_pi_apply k).comp
        hXRm.snd))).aestronglyMeasurable) M (Filter.Eventually.of_forall fun ω => by
          simpa [Real.norm_eq_abs] using hM _)
    rw [integral_sub hint (integrable_const c), hEφ j]
    simp
  have hYp : ∀ j, P.real {ω | Y j ω ≠ 0} ≤ min 1 (t0 / ((j + 1 : ℕ) : ℝ)) / K := by
    intro j
    set c' := min 1 (t0 / ((j + 1 : ℕ) : ℝ))
    have hc0 : 0 ≤ c' := le_min zero_le_one (by positivity)
    have hc1 : c' ≤ 1 := min_le_left _ _
    have hsub : {ω | Y j ω ≠ 0} ⊆ V (j + 1) ⁻¹' Set.Iic c' ∩ A (j + 1) ⁻¹' {k} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, hY, hζ] at hω
      by_contra hn
      apply hω
      have : ¬ (V (j + 1) ω ≤ c' ∧ A (j + 1) ω = k) := by
        intro h; exact hn ⟨h.1, h.2⟩
      rw [if_neg this, zero_mul]
    calc P.real {ω | Y j ω ≠ 0} ≤ P.real (V (j + 1) ⁻¹' Set.Iic c' ∩ A (j + 1) ⁻¹' {k}) :=
          measureReal_mono hsub
      _ = c' / K := by
          rw [measureReal_def, rsc_prob_explore P V A hprim.coins k (j + 1) (by omega) c' hc0 hc1,
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            div_eq_mul_inv]
  have hmsum : ∑ j ∈ Finset.range T, min 1 (t0 / ((j + 1 : ℕ) : ℝ)) / K ≤ m := by
    have := rsc_sum_range_eq_Icc (fun s => min 1 (t0 / (s : ℝ)) / K) T
    rw [this]; exact hm
  have hM2 : (0 : ℝ) < 2 * M := by linarith
  have hτ2 : τ ≤ 2 * m * (2 * M) := by linarith
  have hup := sparse_chernoff P Y hind hYm (2 * M) hM2 hYbd hYmean _ hYp (Finset.range T) m hmsum τ hτ hτ2
  -- lower tail via -Y
  have hindn : iIndepFun (fun j => fun ω => -Y j ω) P := by
    have := hind.comp (fun _ (x : ℝ) => -x) (fun _ => measurable_neg)
    exact this
  have hlow := sparse_chernoff P (fun j ω => -Y j ω) hindn (fun j => (hYm j).neg) (2 * M) hM2
    (fun j ω => by simpa [abs_neg] using hYbd j ω)
    (fun j => by rw [integral_neg, hYmean j, neg_zero]) _
    (fun j => by simpa [neg_ne_zero] using hYp j) (Finset.range T) m hmsum τ hτ hτ2
  have hexp : Real.exp (-(τ ^ 2 / (4 * m * (2 * M) ^ 2))) = Real.exp (-(τ ^ 2 / (16 * m * M ^ 2))) := by
    congr 1; ring
  rw [hexp] at hup hlow
  have hset : {ω | τ ≤ |∑ s ∈ randomSet t0 (fun s => V s ω) (fun s => A s ω) k T,
        (φ (X s ω, R s ω k) - c)|} ⊆
      {ω | τ ≤ ∑ j ∈ Finset.range T, Y j ω} ∪ {ω | τ ≤ ∑ j ∈ Finset.range T, -Y j ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, hsum ω] at hω
    simp only [Set.mem_union, Set.mem_setOf_eq, Finset.sum_neg_distrib]
    rcases le_abs'.mp hω with h | h
    · right; linarith
    · left; exact h
  calc _ ≤ P.real ({ω | τ ≤ ∑ j ∈ Finset.range T, Y j ω} ∪
          {ω | τ ≤ ∑ j ∈ Finset.range T, -Y j ω}) := measureReal_mono hset
    _ ≤ P.real {ω | τ ≤ ∑ j ∈ Finset.range T, Y j ω} +
          P.real {ω | τ ≤ ∑ j ∈ Finset.range T, -Y j ω} := measureReal_union_le _ _
    _ ≤ _ := by linarith

