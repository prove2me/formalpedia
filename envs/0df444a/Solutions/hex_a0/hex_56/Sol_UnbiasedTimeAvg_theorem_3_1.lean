-- Prove2me | solution 1 for UnbiasedTimeAvg.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T17:45:57.471+00:00
-- url     : https://prove2.me/submissions/424b84a8-1db7-4e13-8cde-d7c6610a6868

import Mathlib
import Definitions.hex_12.hex_65.Def_UnbiasedTimeAvg_increment

open MeasureTheory ProbabilityTheory Filter Topology UnbiasedTimeAvg
open scoped ENNReal

private lemma memLp_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → Ω → ℝ) (hY : ∀ l, MemLp (Y l) 2 P) (l : ℕ) :
    MemLp (increment Y l) 2 P := by
  cases l with
  | zero => exact hY 0
  | succ l => exact (hY (l + 1)).sub (hY l)

private lemma indepFun_indicator_increment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → Ω → ℝ) (N : Ω → ℕ) (hN_indep : IndepFun N (fun ω l => Y l ω) P) (l : ℕ) :
    IndepFun (Set.indicator {ω | N ω = l} (fun _ => (1 : ℝ))) (increment Y l) P := by
  have hφ : Measurable (Set.indicator ({l} : Set ℕ) (fun _ => (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_singleton l)
  have hψ : Measurable (fun v : ℕ → ℝ => match l with | 0 => v 0 | k + 1 => v (k + 1) - v k) := by
    cases l with
    | zero => exact measurable_pi_apply 0
    | succ k => exact (measurable_pi_apply (k + 1)).sub (measurable_pi_apply k)
  have hcomp := hN_indep.comp hφ hψ
  convert hcomp using 1
  · funext ω
    by_cases h : N ω = l
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  · cases l <;> rfl

private lemma integral_set_eq_mul_of_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {S : Set Ω} (hS : MeasurableSet S)
    {g : Ω → ℝ} (hg : Integrable g P)
    (hindep : IndepFun (Set.indicator S (fun _ => (1 : ℝ))) g P) :
    ∫ ω in S, g ω ∂P = P.real S * ∫ ω, g ω ∂P := by
  have h1 : Integrable (Set.indicator S (fun _ => (1 : ℝ))) P :=
    (integrable_const (1 : ℝ)).indicator hS
  have hmul : ∫ ω, Set.indicator S (fun _ => (1 : ℝ)) ω * g ω ∂P =
      (∫ ω, Set.indicator S (fun _ => (1 : ℝ)) ω ∂P) * ∫ ω, g ω ∂P :=
    hindep.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable hg.aestronglyMeasurable
  have hleft : ∫ ω, Set.indicator S (fun _ => (1 : ℝ)) ω * g ω ∂P = ∫ ω in S, g ω ∂P := by
    rw [← integral_indicator hS]
    congr 1
    funext ω
    by_cases h : ω ∈ S <;> simp [Set.indicator, h]
  have hright : ∫ ω, Set.indicator S (fun _ => (1 : ℝ)) ω ∂P = P.real S := by
    rw [integral_indicator_const _ hS, smul_eq_mul, mul_one]
  rw [← hleft, hmul, hright]

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : ℕ → Ω → ℝ) (hY : ∀ l, MemLp (Y l) 2 P) (μY : ℝ)
    (hμY : Tendsto (fun l => ∫ ω, Y l ω ∂P) atTop (𝓝 μY))
    (p : ℕ → ℝ) (hp_pos : ∀ l, 0 < p l)
    (N : Ω → ℕ) (hN : Measurable N) (hN_indep : IndepFun N (fun ω l => Y l ω) P)
    (hN_law : ∀ l, P {ω | N ω = l} = ENNReal.ofReal (p l))
    (hfin : Summable (fun l => (∫ ω, (increment Y l ω) ^ 2 ∂P) / p l)) :
    MemLp (fun ω => increment Y (N ω) ω / p (N ω)) 2 P ∧
    ∫ ω, increment Y (N ω) ω / p (N ω) ∂P = μY ∧
    ∫ ω, (increment Y (N ω) ω / p (N ω)) ^ 2 ∂P
      = ∑' l, (∫ ω, (increment Y l ω) ^ 2 ∂P) / p l := by
  let Z : Ω → ℝ := fun ω => increment Y (N ω) ω / p (N ω)
  let S : ℕ → Set Ω := fun l => {ω | N ω = l}
  have hS_meas : ∀ l, MeasurableSet (S l) := fun l => hN (measurableSet_singleton l)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro l₁ l₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hS_univ : (⋃ l, S l) = Set.univ := by
    ext ω
    simp [S]
  have hPreal : ∀ l, P.real (S l) = p l := fun l => by
    simp only [Measure.real, S, hN_law l, ENNReal.toReal_ofReal (le_of_lt (hp_pos l))]
  have hΔ_memLp : ∀ l, MemLp (increment Y l) 2 P := memLp_increment Y hY
  have hΔ_int : ∀ l, Integrable (increment Y l) P := fun l => (hΔ_memLp l).integrable one_le_two
  have hΔ_sq_int : ∀ l, Integrable (fun ω => (increment Y l ω) ^ 2) P := fun l =>
    (hΔ_memLp l).integrable_sq
  have hZ_aesm : AEStronglyMeasurable Z P := by
    let Zₙ : ℕ → Ω → ℝ := fun n ω =>
      ∑ l ∈ Finset.range n, (S l).indicator (fun ω => increment Y l ω / p l) ω
    have hZₙ_aesm : ∀ n, AEStronglyMeasurable (Zₙ n) P := fun n => by
      have h := Finset.aestronglyMeasurable_sum (Finset.range n) (f := fun l ω =>
          (S l).indicator (fun ω => increment Y l ω / p l) ω) fun l _ => by
        have hdiv : AEStronglyMeasurable (fun ω => increment Y l ω / p l) P := by
          have : (fun ω => increment Y l ω / p l) = fun ω => (p l)⁻¹ * increment Y l ω := by
            funext ω; ring
          rw [this]
          exact ((hΔ_memLp l).const_mul (p l)⁻¹).aestronglyMeasurable
        exact hdiv.indicator (hS_meas l)
      convert h using 1
      funext ω
      simp [Zₙ, Finset.sum_apply]
    have htend : ∀ᵐ ω ∂P, Tendsto (fun n => Zₙ n ω) atTop (𝓝 (Z ω)) := Filter.Eventually.of_forall fun ω => by
      refine tendsto_atTop_of_eventually_const (i₀ := N ω + 1) fun n hn => ?_
      simp only [Zₙ, Z]
      rw [Finset.sum_eq_single (N ω)]
      · simp [S]
      · intro l _ hne
        simp [S, Ne.symm hne]
      · intro hnotmem
        exact absurd (Finset.mem_range.mpr (by omega)) hnotmem
    exact aestronglyMeasurable_of_tendsto_ae atTop hZₙ_aesm htend
  -- Compute lintegral of ‖Z ω‖ₑ ^ 2 over each S l
  have hlint_piece : ∀ l, ∫⁻ ω in S l, ENNReal.ofReal ((Z ω) ^ 2) ∂P =
      ENNReal.ofReal ((∫ ω, (increment Y l ω) ^ 2 ∂P) / p l) := fun l => by
    have heq : Set.EqOn (fun ω => ENNReal.ofReal ((Z ω) ^ 2))
        (fun ω => ENNReal.ofReal ((increment Y l ω / p l) ^ 2)) (S l) := fun ω hω => by
      simp only [Set.mem_ofPred_eq, S] at hω
      simp [Z, hω]
    rw [setLIntegral_congr_fun (hS_meas l) heq]
    have hint_div : Integrable (fun ω => (increment Y l ω / p l) ^ 2) (P.restrict (S l)) := by
      have : (fun ω => (increment Y l ω / p l) ^ 2) =
          (fun ω => (p l ^ 2)⁻¹ * (increment Y l ω) ^ 2) := by
        funext ω; ring
      rw [this]
      exact ((hΔ_sq_int l).const_mul _).integrableOn
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)]
    congr 1
    have hmul_eq : (fun ω => (increment Y l ω / p l) ^ 2) =
        (fun ω => (p l ^ 2)⁻¹ * (increment Y l ω) ^ 2) := by
      funext ω; ring
    rw [hmul_eq, integral_const_mul]
    have hindep_sq : IndepFun (Set.indicator (S l) (fun _ => (1 : ℝ)))
        (fun ω => (increment Y l ω) ^ 2) P :=
      (indepFun_indicator_increment Y N hN_indep l).comp measurable_id (measurable_id.pow_const 2)
    rw [integral_set_eq_mul_of_indep (hS_meas l) (hΔ_sq_int l) hindep_sq, hPreal l]
    have hpl : p l ≠ 0 := ne_of_gt (hp_pos l)
    field_simp
  have hlint_total : ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ 2) ∂P =
      ENNReal.ofReal (∑' l, (∫ ω, (increment Y l ω) ^ 2 ∂P) / p l) := by
    have h1 : ∫⁻ ω, ENNReal.ofReal ((Z ω) ^ 2) ∂P =
        ∫⁻ ω in ⋃ l, S l, ENNReal.ofReal ((Z ω) ^ 2) ∂P := by
      rw [hS_univ, Measure.restrict_univ]
    rw [h1, lintegral_iUnion hS_meas hS_disj]
    simp_rw [hlint_piece]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun l => div_nonneg (integral_nonneg fun ω => sq_nonneg _)
      (le_of_lt (hp_pos l))) hfin]
  have hZ_memLp : MemLp Z 2 P := by
    refine ⟨hZ_aesm, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num),
      ENNReal.toReal_ofNat]
    have hconv : (fun ω => ‖Z ω‖ₑ ^ (2 : ℝ)) = fun ω => ENNReal.ofReal ((Z ω) ^ 2) := by
      funext ω
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, Real.enorm_eq_ofReal_abs,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hconv, hlint_total]
    exact ENNReal.ofReal_lt_top
  have hZ_sq_int : Integrable (fun ω => (Z ω) ^ 2) P := hZ_memLp.integrable_sq
  have hZ_sq_eq : ∫ ω, (Z ω) ^ 2 ∂P = ∑' l, (∫ ω, (increment Y l ω) ^ 2 ∂P) / p l := by
    have hof := ofReal_integral_eq_lintegral_ofReal hZ_sq_int
      (Filter.Eventually.of_forall fun ω => sq_nonneg _)
    rw [hlint_total] at hof
    have hnonneg_lhs : 0 ≤ ∫ ω, (Z ω) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have hnonneg_rhs : 0 ≤ ∑' l, (∫ ω, (increment Y l ω) ^ 2 ∂P) / p l :=
      tsum_nonneg fun l => div_nonneg (integral_nonneg fun ω => sq_nonneg _) (le_of_lt (hp_pos l))
    exact (ENNReal.ofReal_eq_ofReal_iff hnonneg_lhs hnonneg_rhs).mp hof
  have hZ_int : Integrable Z P := hZ_memLp.integrable one_le_two
  have hZ_exp : ∫ ω, Z ω ∂P = μY := by
    have hhasSum : HasSum (fun l => ∫ ω in S l, Z ω ∂P) (∫ ω in ⋃ l, S l, Z ω ∂P) :=
      hasSum_integral_iUnion hS_meas hS_disj hZ_int.integrableOn
    rw [hS_univ, Measure.restrict_univ] at hhasSum
    have hpiece : ∀ l, ∫ ω in S l, Z ω ∂P = ∫ ω, increment Y l ω ∂P := fun l => by
      have heq : Set.EqOn Z (fun ω => increment Y l ω / p l) (S l) := fun ω hω => by
        simp only [Set.mem_ofPred_eq, S] at hω
        simp [Z, hω]
      rw [setIntegral_congr_fun (hS_meas l) heq]
      simp_rw [div_eq_inv_mul]
      rw [integral_const_mul,
        integral_set_eq_mul_of_indep (hS_meas l) (hΔ_int l)
          (indepFun_indicator_increment Y N hN_indep l),
        hPreal l]
      have hpl : p l ≠ 0 := ne_of_gt (hp_pos l)
      field_simp
    simp_rw [hpiece] at hhasSum
    have htend1 : Tendsto (fun n => ∑ l ∈ Finset.range (n + 1), ∫ ω, increment Y l ω ∂P)
        atTop (𝓝 (∫ ω, Z ω ∂P)) :=
      hhasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have htel : ∀ n, ∑ l ∈ Finset.range (n + 1), ∫ ω, increment Y l ω ∂P = ∫ ω, Y n ω ∂P := by
      intro n
      induction n with
      | zero => simp [increment]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        simp only [increment]
        rw [integral_sub ((hY (n + 1)).integrable one_le_two) ((hY n).integrable one_le_two)]
        ring
    simp_rw [htel] at htend1
    exact tendsto_nhds_unique htend1 hμY
  exact ⟨hZ_memLp, hZ_exp, hZ_sq_eq⟩
