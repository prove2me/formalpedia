-- Prove2me | solution 1 for StochLinOpt.ConfBall2.predictable_hoeffding_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:37:25.254359+00:00
-- url     : https://prove2.me/submissions/260bfa39-e6d3-402d-8672-5af0d4c0d626

import Mathlib
open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace StochLinOpt.ConfBall2.PH

lemma int_bdd {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ ω, |f ω| ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact h ω))

lemma exp_convex_pt (u c l : ℝ) (hl : l ∈ Set.Icc (-1:ℝ) 1) :
    Real.exp (u * (l - c)) ≤
      (Real.exp (u * (-1 - c)) + Real.exp (u * (1 - c))) / 2 +
        l * ((Real.exp (u * (1 - c)) - Real.exp (u * (-1 - c))) / 2) := by
  obtain ⟨h1, h2⟩ := hl
  have := convexOn_exp.2 (Set.mem_univ (u * (1 - c))) (Set.mem_univ (u * (-1 - c)))
    (show (0:ℝ) ≤ (1 + l) / 2 by linarith) (show (0:ℝ) ≤ (1 - l) / 2 by linarith) (by ring)
  simp only [smul_eq_mul] at this
  have e : (1 + l) / 2 * (u * (1 - c)) + (1 - l) / 2 * (u * (-1 - c)) = u * (l - c) := by ring
  rw [e] at this
  linarith

lemma exp_le_two (u c a Cu : ℝ) (hu : |u| ≤ Cu) (hc : c ∈ Set.Icc (-1:ℝ) 1)
    (ha : a = 1 ∨ a = -1) : |Real.exp (u * (a - c))| ≤ Real.exp (2 * Cu) := by
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hac : |a - c| ≤ 2 := by
    obtain ⟨h1, h2⟩ := hc
    rcases ha with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith
  calc u * (a - c) ≤ |u * (a - c)| := le_abs_self _
    _ = |u| * |a - c| := abs_mul _ _
    _ ≤ Cu * 2 := mul_le_mul hu hac (abs_nonneg _) (le_trans (abs_nonneg _) hu)
    _ = 2 * Cu := by ring

lemma hoeff_two_point {c u : ℝ} (hc : c ∈ Set.Icc (-1:ℝ) 1) :
    ((1 - c) * Real.exp (u * (-1 - c)) + (1 + c) * Real.exp (u * (1 - c))) / 2 ≤
      Real.exp (u ^ 2 / 2) := by
  obtain ⟨hc1, hc2⟩ := hc
  let μ : Measure Bool := ENNReal.ofReal ((1 + c) / 2) • Measure.dirac true +
    ENNReal.ofReal ((1 - c) / 2) • Measure.dirac false
  have ht : μ.real {true} = (1 + c) / 2 := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ (1 + c) / 2)]
  have hf : μ.real {false} = (1 - c) / 2 := by
    simp [μ, Measure.real, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ (1 - c) / 2)]
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    rw [show (1 + c) / 2 + (1 - c) / 2 = (1:ℝ) by ring]; simp
  let X : Bool → ℝ := fun b => if b then 1 - c else -1 - c
  have hX : AEMeasurable X μ := (measurable_of_finite X).aemeasurable
  have hb : ∀ᵐ b ∂μ, X b ∈ Set.Icc (-1 - c) (1 - c) := by
    refine Filter.Eventually.of_forall (fun b => ?_)
    cases b <;> simp [X] <;> linarith
  have hm : μ[X] = 0 := by
    rw [integral_fintype]
    · simp [X, ht, hf]
      ring
    · exact Integrable.of_finite
  have h := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hX hb hm).mgf_le u
  have hmgf : mgf X μ u = ((1 - c) * Real.exp (u * (-1 - c)) + (1 + c) * Real.exp (u * (1 - c))) / 2 := by
    simp only [mgf]
    rw [integral_fintype]
    · simp [X, ht, hf]
      ring
    · exact Integrable.of_finite
  rw [hmgf] at h
  convert h using 2
  have : ‖(1 - c) - (-1 - c)‖₊ = 2 := by
    rw [show (1 - c) - (-1 - c) = (2:ℝ) by ring]; simp
  rw [this]; push_cast; ring

lemma step {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    {m' : MeasurableSpace Ω} (hm' : m' ≤ m0) (Y u l c : Ω → ℝ)
    (hY : Measurable[m'] Y) (hY0 : ∀ ω, 0 ≤ Y ω) (CY : ℝ) (hYb : ∀ ω, Y ω ≤ CY)
    (hu : Measurable[m'] u) (Cu : ℝ) (hub : ∀ ω, |u ω| ≤ Cu)
    (hl : Measurable[m0] l) (hlb : ∀ ω, l ω ∈ Set.Icc (-1:ℝ) 1)
    (hc : Measurable[m'] c) (hcb : ∀ ω, c ω ∈ Set.Icc (-1:ℝ) 1)
    (hcond : P[l | m'] =ᵐ[P] c) :
    ∫ ω, Y ω * Real.exp (u ω * (l ω - c ω)) ∂P ≤ ∫ ω, Y ω * Real.exp (u ω ^ 2 / 2) ∂P := by
  set A : Ω → ℝ := fun ω => Real.exp (u ω * (-1 - c ω)) with hA
  set B : Ω → ℝ := fun ω => Real.exp (u ω * (1 - c ω)) with hB
  have hAm : Measurable[m'] A := Real.measurable_exp.comp (hu.mul (measurable_const.sub hc))
  have hBm : Measurable[m'] B := Real.measurable_exp.comp (hu.mul (measurable_const.sub hc))
  have hAb : ∀ ω, |A ω| ≤ Real.exp (2 * Cu) := fun ω =>
    exp_le_two (u ω) (c ω) (-1) Cu (hub ω) (hcb ω) (Or.inr rfl)
  have hBb : ∀ ω, |B ω| ≤ Real.exp (2 * Cu) := fun ω =>
    exp_le_two (u ω) (c ω) 1 Cu (hub ω) (hcb ω) (Or.inl rfl)
  have hYabs : ∀ ω, |Y ω| ≤ CY := fun ω => by rw [abs_of_nonneg (hY0 ω)]; exact hYb ω
  set Z : Ω → ℝ := fun ω => Y ω * ((B ω - A ω) / 2) with hZ
  have hZm : Measurable[m'] Z := hY.mul ((hBm.sub hAm).div_const 2)
  have hZb : ∀ ω, |Z ω| ≤ CY * Real.exp (2 * Cu) := by
    intro ω
    rw [hZ, abs_mul]
    apply mul_le_mul (hYabs ω) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hYabs ω))
    rw [abs_div, abs_two]
    have := abs_sub (B ω) (A ω)
    linarith [hAb ω, hBb ω]
  have hlabs : ∀ ω, |l ω| ≤ 1 := fun ω => abs_le.mpr (hlb ω)
  have hcabs : ∀ ω, |c ω| ≤ 1 := fun ω => abs_le.mpr (hcb ω)
  -- integrability
  have iZl : Integrable (fun ω => Z ω * l ω) P :=
    int_bdd ((hZm.mono hm' le_rfl).mul hl) (CY * Real.exp (2 * Cu) * 1) (fun ω => by
      rw [abs_mul]; exact mul_le_mul (hZb ω) (hlabs ω) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hZb ω)))
  have iZc : Integrable (fun ω => Z ω * c ω) P :=
    int_bdd ((hZm.mul hc).mono hm' le_rfl) (CY * Real.exp (2 * Cu) * 1) (fun ω => by
      rw [abs_mul]; exact mul_le_mul (hZb ω) (hcabs ω) (abs_nonneg _)
        (le_trans (abs_nonneg _) (hZb ω)))
  have iYG : Integrable (fun ω => Y ω * ((A ω + B ω) / 2)) P :=
    int_bdd ((hY.mul ((hAm.add hBm).div_const 2)).mono hm' le_rfl)
      (CY * Real.exp (2 * Cu)) (fun ω => by
        rw [abs_mul]
        apply mul_le_mul (hYabs ω) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hYabs ω))
        rw [abs_div, abs_two]
        have := abs_add_le (A ω) (B ω)
        linarith [hAb ω, hBb ω])
  have hlint : Integrable l P := int_bdd hl 1 hlabs
  have iL : Integrable (fun ω => Y ω * Real.exp (u ω * (l ω - c ω))) P :=
    int_bdd ((hY.mono hm' le_rfl).mul (Real.measurable_exp.comp
      ((hu.mono hm' le_rfl).mul (hl.sub (hc.mono hm' le_rfl)))))
      (CY * Real.exp (2 * Cu)) (fun ω => by
        rw [abs_mul]
        apply mul_le_mul (hYabs ω) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hYabs ω))
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have hac : |l ω - c ω| ≤ 2 := by
          have := abs_sub (l ω) (c ω); linarith [hlabs ω, hcabs ω]
        calc u ω * (l ω - c ω) ≤ |u ω * (l ω - c ω)| := le_abs_self _
          _ = |u ω| * |l ω - c ω| := abs_mul _ _
          _ ≤ Cu * 2 := mul_le_mul (hub ω) hac (abs_nonneg _) (le_trans (abs_nonneg _) (hub ω))
          _ = 2 * Cu := by ring)
  have iR : Integrable (fun ω => Y ω * Real.exp (u ω ^ 2 / 2)) P :=
    int_bdd ((hY.mul (Real.measurable_exp.comp ((hu.pow_const 2).div_const 2))).mono hm' le_rfl)
      (CY * Real.exp (Cu ^ 2 / 2)) (fun ω => by
        rw [abs_mul]
        apply mul_le_mul (hYabs ω) _ (abs_nonneg _) (le_trans (abs_nonneg _) (hYabs ω))
        rw [abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_exp.mpr
        have : u ω ^ 2 ≤ Cu ^ 2 := by
          have := hub ω
          have h0 : 0 ≤ Cu := le_trans (abs_nonneg _) this
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        linarith)
  -- pull-out
  have hpull : ∫ ω, Z ω * l ω ∂P = ∫ ω, Z ω * c ω ∂P := by
    calc ∫ ω, Z ω * l ω ∂P = ∫ ω, (P[Z * l | m']) ω ∂P := (integral_condExp hm').symm
      _ = ∫ ω, (Z * P[l | m']) ω ∂P :=
          integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hZm.stronglyMeasurable iZl hlint)
      _ = ∫ ω, Z ω * c ω ∂P := by
          apply integral_congr_ae
          filter_upwards [hcond] with ω hω
          simp [hω]
  calc ∫ ω, Y ω * Real.exp (u ω * (l ω - c ω)) ∂P
      ≤ ∫ ω, (Y ω * ((A ω + B ω) / 2) + Z ω * l ω) ∂P := by
        apply integral_mono iL (iYG.add iZl)
        intro ω
        have h := exp_convex_pt (u ω) (c ω) (l ω) (hlb ω)
        have := mul_le_mul_of_nonneg_left h (hY0 ω)
        simp only [Pi.add_apply, hZ, hA, hB] at this ⊢
        nlinarith [this]
    _ = ∫ ω, (Y ω * ((A ω + B ω) / 2) + Z ω * c ω) ∂P := by
        rw [integral_add iYG iZl, integral_add iYG iZc, hpull]
    _ ≤ ∫ ω, Y ω * Real.exp (u ω ^ 2 / 2) ∂P := by
        apply integral_mono (iYG.add iZc) iR
        intro ω
        have h := hoeff_two_point (u := u ω) (hcb ω)
        have := mul_le_mul_of_nonneg_left h (hY0 ω)
        simp only [Pi.add_apply, hZ, hA, hB]
        have e : Y ω * ((Real.exp (u ω * (-1 - c ω)) + Real.exp (u ω * (1 - c ω))) / 2) +
            Y ω * ((Real.exp (u ω * (1 - c ω)) - Real.exp (u ω * (-1 - c ω))) / 2) * c ω =
            Y ω * (((1 - c ω) * Real.exp (u ω * (-1 - c ω)) +
              (1 + c ω) * Real.exp (u ω * (1 - c ω))) / 2) := by ring
        rw [e]; exact this

end StochLinOpt.ConfBall2.PH

namespace StochLinOpt.ConfBall2

theorem main_tail {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ m) (ℓ c s : ℕ → Ω → ℝ) (N : ℕ) {K a v : ℝ}
    (ha : 0 < a) (hv : 0 < v)
    (hℓm : ∀ i ∈ Finset.Ico 1 N, Measurable[F (i + 1)] (ℓ i))
    (hℓb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, ℓ i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcm : ∀ i ∈ Finset.Ico 1 N, Measurable[F i] (c i))
    (hcb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, c i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcond : ∀ i ∈ Finset.Ico 1 N, P[ℓ i | F i] =ᵐ[P] c i)
    (hsm : ∀ i ∈ Finset.Ico 1 N, Measurable[F i] (s i))
    (hsb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, |s i ω| ≤ K) :
    P {ω | a ≤ ∑ i ∈ Finset.Ico 1 N, s i ω * (ℓ i ω - c i ω) ∧
        ∑ i ∈ Finset.Ico 1 N, s i ω ^ 2 ≤ v} ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) := by
  set θ : ℝ := a / v with hθ
  have hθpos : 0 < θ := div_pos ha hv
  let S : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.Ico 1 k, s i ω * (ℓ i ω - c i ω)
  let Q : ℕ → Ω → ℝ := fun k ω => ∑ i ∈ Finset.Ico 1 k, s i ω ^ 2
  let W : ℕ → Ω → ℝ := fun k ω => Real.exp (θ * S k ω - θ ^ 2 / 2 * Q k ω)
  have hmemN : ∀ {k i}, k ≤ N → i ∈ Finset.Ico 1 k → i ∈ Finset.Ico 1 N := by
    intro k i hk hi; simp only [Finset.mem_Ico] at hi ⊢; omega
  have hWm : ∀ k ≤ N, Measurable[F k] (W k) := by
    intro k hk
    apply Real.measurable_exp.comp
    apply Measurable.sub
    · apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i hi
      have hi' := hmemN hk hi
      have hik : i + 1 ≤ k := by simp only [Finset.mem_Ico] at hi; omega
      have hik' : i ≤ k := by omega
      exact ((hsm i hi').mono (F.mono hik') le_rfl).mul
        (((hℓm i hi').mono (F.mono hik) le_rfl).sub ((hcm i hi').mono (F.mono hik') le_rfl))
    · apply Measurable.const_mul
      apply Finset.measurable_sum
      intro i hi
      have hi' := hmemN hk hi
      have hik' : i ≤ k := by simp only [Finset.mem_Ico] at hi; omega
      exact ((hsm i hi').mono (F.mono hik') le_rfl).pow_const 2
  have hWpos : ∀ k ω, 0 < W k ω := fun k ω => Real.exp_pos _
  have hWb : ∀ k ≤ N, ∀ ω, W k ω ≤ Real.exp (θ * ∑ i ∈ Finset.Ico 1 k, (2 * K)) := by
    intro k hk ω
    apply Real.exp_le_exp.mpr
    have h1 : S k ω ≤ ∑ i ∈ Finset.Ico 1 k, (2 * K) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := hmemN hk hi
      have hl := hℓb i hi' ω
      have hc := hcb i hi' ω
      have he : |ℓ i ω - c i ω| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [hl.1, hl.2, hc.1, hc.2]
      calc s i ω * (ℓ i ω - c i ω) ≤ |s i ω * (ℓ i ω - c i ω)| := le_abs_self _
        _ = |s i ω| * |ℓ i ω - c i ω| := abs_mul _ _
        _ ≤ K * 2 := mul_le_mul (hsb i hi' ω) he (abs_nonneg _)
            (le_trans (abs_nonneg _) (hsb i hi' ω))
        _ = 2 * K := by ring
    have h2 : 0 ≤ Q k ω := Finset.sum_nonneg (fun i _ => sq_nonneg _)
    have h3 : 0 ≤ θ ^ 2 / 2 * Q k ω := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hθpos.le]
  have hWint : ∀ k ≤ N, Integrable (W k) P := by
    intro k hk
    refine PH.int_bdd ((hWm k hk).mono (F.le k) le_rfl)
      (Real.exp (θ * ∑ i ∈ Finset.Ico 1 k, (2 * K))) (fun ω => ?_)
    rw [abs_of_pos (hWpos k ω)]; exact hWb k hk ω
  have hW1 : ∀ k ≤ N, ∫ ω, W k ω ∂P ≤ 1 := by
    intro k
    induction k with
    | zero => intro _; simp [W, S, Q]
    | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [W, S, Q]
      have hkN : k ∈ Finset.Ico 1 N := by simp only [Finset.mem_Ico]; omega
      have hsplit : ∀ ω, W (k + 1) ω =
          (W k ω * Real.exp (-((θ * s k ω) ^ 2 / 2))) *
            Real.exp ((θ * s k ω) * (ℓ k ω - c k ω)) := by
        intro ω
        simp only [W, S, Q]
        rw [Finset.sum_Ico_succ_top hk0, Finset.sum_Ico_succ_top hk0, ← Real.exp_add,
          ← Real.exp_add]
        congr 1; ring
      have hback : ∀ ω, (W k ω * Real.exp (-((θ * s k ω) ^ 2 / 2))) *
          Real.exp ((θ * s k ω) ^ 2 / 2) = W k ω := by
        intro ω
        rw [mul_assoc, ← Real.exp_add]; simp
      have hY : Measurable[F k] (fun ω => W k ω * Real.exp (-((θ * s k ω) ^ 2 / 2))) :=
        (hWm k (by omega)).mul (Real.measurable_exp.comp
          ((((hsm k hkN).const_mul θ).pow_const 2).div_const 2).neg)
      have hstep := PH.step P (F.le k) (fun ω => W k ω * Real.exp (-((θ * s k ω) ^ 2 / 2)))
        (fun ω => θ * s k ω) (ℓ k) (c k) hY
        (fun ω => mul_nonneg (hWpos k ω).le (Real.exp_pos _).le)
        (Real.exp (θ * ∑ i ∈ Finset.Ico 1 k, (2 * K)))
        (fun ω => by
          have := hWb k (by omega) ω
          have h2 : Real.exp (-((θ * s k ω) ^ 2 / 2)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; have := sq_nonneg (θ * s k ω); linarith
          calc W k ω * Real.exp (-((θ * s k ω) ^ 2 / 2)) ≤ W k ω * 1 :=
                mul_le_mul_of_nonneg_left h2 (hWpos k ω).le
            _ ≤ _ := by rw [mul_one]; exact this)
        ((hsm k hkN).const_mul θ) (θ * K)
        (fun ω => by rw [abs_mul, abs_of_pos hθpos]; exact mul_le_mul_of_nonneg_left (hsb k hkN ω) hθpos.le)
        ((hℓm k hkN).mono (F.le _) le_rfl) (hℓb k hkN) (hcm k hkN) (hcb k hkN) (hcond k hkN)
      calc ∫ ω, W (k + 1) ω ∂P
          = ∫ ω, (W k ω * Real.exp (-((θ * s k ω) ^ 2 / 2))) *
              Real.exp ((θ * s k ω) * (ℓ k ω - c k ω)) ∂P := by
            congr 1; funext ω; exact hsplit ω
        _ ≤ _ := hstep
        _ = ∫ ω, W k ω ∂P := by congr 1; funext ω; exact hback ω
        _ ≤ 1 := ih (by omega)
  -- Markov
  set ε := Real.exp (a ^ 2 / (2 * v)) with hε
  have hεpos : 0 < ε := Real.exp_pos _
  have hsub : {ω | a ≤ ∑ i ∈ Finset.Ico 1 N, s i ω * (ℓ i ω - c i ω) ∧
        ∑ i ∈ Finset.Ico 1 N, s i ω ^ 2 ≤ v} ⊆ {ω | ε ≤ W N ω} := by
    intro ω hω
    obtain ⟨h1, h2⟩ := hω
    simp only [Set.mem_setOf_eq, hε, W, S, Q]
    apply Real.exp_le_exp.mpr
    have e : a ^ 2 / (2 * v) = θ * a - θ ^ 2 / 2 * v := by
      rw [hθ]; field_simp; ring
    rw [e]
    have hθ2 : 0 ≤ θ ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hθpos.le, mul_le_mul_of_nonneg_left h2 hθ2]
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (fun ω => (hWpos N ω).le)) (hWint N le_rfl) ε
  have hreal : P.real {ω | ε ≤ W N ω} ≤ ε⁻¹ := by
    have h1 := hmk.trans (hW1 N le_rfl)
    calc P.real {ω | ε ≤ W N ω} = ε⁻¹ * (ε * P.real {ω | ε ≤ W N ω}) := by
          rw [← mul_assoc, inv_mul_cancel₀ hεpos.ne', one_mul]
      _ ≤ ε⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hεpos.le)
      _ = ε⁻¹ := mul_one _
  have hinv : ε⁻¹ = Real.exp (-a ^ 2 / (2 * v)) := by
    rw [hε, ← Real.exp_neg]; congr 1; ring
  calc P _ ≤ P {ω | ε ≤ W N ω} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) := by
      rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le, ← hinv]
      exact hreal

end StochLinOpt.ConfBall2


open StochLinOpt.ConfBall2 in
theorem solution {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ m) (ℓ c s : ℕ → Ω → ℝ) (N : ℕ) {K a v : ℝ}
    (ha : 0 < a) (hv : 0 < v)
    (hℓm : ∀ i ∈ Finset.Ico 1 N, Measurable[F (i + 1)] (ℓ i))
    (hℓb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, ℓ i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcm : ∀ i ∈ Finset.Ico 1 N, Measurable[F i] (c i))
    (hcb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, c i ω ∈ Set.Icc (-1 : ℝ) 1)
    (hcond : ∀ i ∈ Finset.Ico 1 N, P[ℓ i | F i] =ᵐ[P] c i)
    (hsm : ∀ i ∈ Finset.Ico 1 N, Measurable[F i] (s i))
    (hsb : ∀ i ∈ Finset.Ico 1 N, ∀ ω, |s i ω| ≤ K) :
    P {ω | a ≤ ∑ i ∈ Finset.Ico 1 N, s i ω * (ℓ i ω - c i ω) ∧
        ∑ i ∈ Finset.Ico 1 N, s i ω ^ 2 ≤ v} ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * v))) :=
  main_tail P F ℓ c s N ha hv hℓm hℓb hcm hcb hcond hsm hsb
