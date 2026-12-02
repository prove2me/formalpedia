-- Prove2me | solution 1 for PosteriorSamplingRL.Regret.theorem1_bayesian_regret
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:33:25.9438+00:00
-- url     : https://prove2.me/submissions/0f75b822-ce5c-43f1-a07c-524e4653b7ca

import Mathlib
import Theorems.hex_98.hex_8f.Thm_PosteriorSamplingRL_Regret_theorem2_regret_equivalence
import Theorems.hex_f0.hex_6a.Thm_PosteriorSamplingRL_Regret_eq8_regret_width_bound
import Theorems.hex_22.hex_9e.Thm_PosteriorSamplingRL_Regret_appB_small_count_bound
import Theorems.hex_17.hex_a5.Thm_PosteriorSamplingRL_Regret_appB_sqrt_count_bound

open MeasureTheory ProbabilityTheory

namespace PosteriorSamplingRL.Regret.Aux1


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


/-- Pathwise bound on the sum of truncated widths (App. B). -/
lemma width_sum_le (R : PSRLRun F ρ f sel μ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hτ : 1 ≤ τ)
    (m : ℕ) (ω : Ω) :
    ∑ k ∈ Finset.range m, ∑ j : Fin τ,
        min (R.β m k (R.st k j.castSucc ω) (R.act k j ω) ω) 1
      ≤ 2 * (τ : ℝ) * S * A
        + Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((m : ℝ) * τ)))
          * Real.sqrt (8 * (S : ℝ) * A * ((m : ℝ) * τ)) := by
  set c := Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((m : ℝ) * τ))) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hterm : ∀ k ∈ Finset.range m, ∀ j : Fin τ,
      min (R.β m k (R.st k j.castSucc ω) (R.act k j ω) ω) 1
        ≤ (if visitCount (R.visits ω) k (R.visits ω k j) ≤ τ then (1 : ℝ) else 0)
          + c * (if τ < visitCount (R.visits ω) k (R.visits ω k j) then
              1 / Real.sqrt (visitCount (R.visits ω) k (R.visits ω k j)) else 0) := by
    intro k hk j
    have hkm : k < m := Finset.mem_range.mp hk
    set N := visitCount (R.visits ω) k (R.visits ω k j) with hN
    have hcount : R.count k (R.st k j.castSucc ω) (R.act k j ω) ω = N := rfl
    by_cases h : N ≤ τ
    · have h' : ¬ τ < N := by omega
      simp only [h, h', if_true, if_false, mul_zero, add_zero]
      exact min_le_right _ _
    · have h' : τ < N := by omega
      simp only [h, h', if_true, if_false, zero_add]
      refine (min_le_left _ _).trans ?_
      unfold PSRLRun.β
      rw [hcount]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      rw [max_eq_right hN1]
      have hNpos : (0 : ℝ) < N := by linarith
      have hlog : Real.log (2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1))
          ≤ Real.log (2 * (S : ℝ) * A * m * ((m : ℝ) * τ)) := by
        have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
        have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
        have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        have hτ' : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
        have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hkm
        apply Real.log_le_log
        · positivity
        · have : (k : ℝ) * τ + 1 ≤ (m : ℝ) * τ := by nlinarith
          have h2 : 0 ≤ 2 * (S : ℝ) * A * m := by positivity
          exact mul_le_mul_of_nonneg_left this h2
      have hS0 : (0 : ℝ) ≤ 14 * S := by positivity
      calc Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((k : ℝ) * τ + 1)) / N)
          ≤ Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((m : ℝ) * τ)) / N) := by
            apply Real.sqrt_le_sqrt
            apply div_le_div_of_nonneg_right _ hNpos.le
            exact mul_le_mul_of_nonneg_left hlog hS0
        _ = c * (1 / Real.sqrt N) := by
            rw [hc, Real.sqrt_div' _ hNpos.le]; ring
  calc ∑ k ∈ Finset.range m, ∑ j : Fin τ,
        min (R.β m k (R.st k j.castSucc ω) (R.act k j ω) ω) 1
      ≤ ∑ k ∈ Finset.range m, ∑ j : Fin τ,
          ((if visitCount (R.visits ω) k (R.visits ω k j) ≤ τ then (1 : ℝ) else 0)
          + c * (if τ < visitCount (R.visits ω) k (R.visits ω k j) then
              1 / Real.sqrt (visitCount (R.visits ω) k (R.visits ω k j)) else 0)) := by
        apply Finset.sum_le_sum; intro k hk
        apply Finset.sum_le_sum; intro j _
        exact hterm k hk j
    _ = (∑ k ∈ Finset.range m, ∑ j : Fin τ,
          (if visitCount (R.visits ω) k (R.visits ω k j) ≤ τ then (1 : ℝ) else 0))
        + c * ∑ k ∈ Finset.range m, ∑ j : Fin τ,
          (if τ < visitCount (R.visits ω) k (R.visits ω k j) then
              1 / Real.sqrt (visitCount (R.visits ω) k (R.visits ω k j)) else 0) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [← Finset.sum_add_distrib]
    _ ≤ 2 * (τ : ℝ) * S * A + c * Real.sqrt (8 * (S : ℝ) * A * ((m : ℝ) * τ)) := by
        gcongr
        · exact appB_small_count_bound S A τ (R.visits ω) m
        · exact appB_sqrt_count_bound S A τ (R.visits ω) m

end PosteriorSamplingRL.Regret.Aux1

open PosteriorSamplingRL.Regret PosteriorSamplingRL.Regret.Aux1

/-- Final arithmetic, case `T > τ² A`. -/
lemma PosteriorSamplingRL.Regret.Aux1.arith_large (s a t u m : ℝ) (hs : 1 ≤ s) (ha : 2 ≤ a)
    (hu : 1 ≤ u) (hm1 : 1 ≤ m) (hlarge : u ^ 2 * a < t) (hm : m < t / u + 1) :
    (u + 1) * (2 * u * s * a + Real.sqrt (14 * s * Real.log (2 * s * a * m * (m * u)))
        * Real.sqrt (8 * s * a * (m * u))) + 2 * u
      ≤ 100 * u * s * Real.sqrt (a * t * Real.log (s * a * t)) := by
  have ht1 : 1 ≤ t := by nlinarith
  have htu : u ≤ t := by nlinarith
  have hu0 : 0 < u := by linarith
  have hmu : m * u ≤ 2 * t := by
    have : m * u < (t / u + 1) * u := by nlinarith
    rw [add_mul, div_mul_cancel₀ _ hu0.ne'] at this; linarith
  have hm2 : m ≤ 2 * t := by nlinarith
  set ℓ := Real.log (s * a * t) with hℓ
  have hsa2 : 2 ≤ s * a := by nlinarith
  have hsat : 2 ≤ s * a * t := by nlinarith
  have hℓ0 : 1 / 2 ≤ ℓ := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hsat
    linarith
  set X := Real.sqrt (a * t * ℓ) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, Real.one_le_sqrt]
    have hat : 2 ≤ a * t := by nlinarith
    nlinarith
  -- log bound
  have hL : Real.log (2 * s * a * m * (m * u)) ≤ 5 * ℓ := by
    have h1 : 2 * s * a * m * (m * u) ≤ 8 * s * a * t ^ 2 := by
      have : m * (m * u) ≤ (2 * t) * (2 * t) := by
        apply mul_le_mul hm2 hmu (by positivity) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * s * a by positivity)]
    have h2 : 8 * s * a * t ^ 2 ≤ (s * a * t) ^ 5 := by
      have hs5 : s ≤ s ^ 5 := by
        calc s = s ^ 1 := (pow_one s).symm
          _ ≤ s ^ 5 := pow_le_pow_right₀ hs (by norm_num)
      have ht5 : t ^ 2 ≤ t ^ 5 := pow_le_pow_right₀ ht1 (by norm_num)
      have ha5 : 8 * a ≤ a ^ 5 := by
        have : (16 : ℝ) ≤ a ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num) ha 4; norm_num at this; linarith
        nlinarith
      rw [mul_pow, mul_pow]
      have : 8 * s * a * t ^ 2 = s * (8 * a) * t ^ 2 := by ring
      rw [this]
      apply mul_le_mul (mul_le_mul hs5 ha5 (by positivity) (by positivity)) ht5
        (by positivity) (by positivity)
    have hpos : 0 < 2 * s * a * m * (m * u) := by positivity
    calc Real.log (2 * s * a * m * (m * u)) ≤ Real.log ((s * a * t) ^ 5) :=
          Real.log_le_log hpos (h1.trans h2)
      _ = 5 * ℓ := by rw [Real.log_pow, hℓ]; norm_num
  -- term 1
  have hT1 : (u + 1) * (2 * u * s * a) ≤ 6 * u * s * X := by
    have hua : u * Real.sqrt a ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq hu0.le, ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt hlarge.le
    have hsa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt (by linarith)
    have h1 : u * a ≤ Real.sqrt (a * t) := by
      rw [Real.sqrt_mul (by linarith)]
      calc u * a = Real.sqrt a * (u * Real.sqrt a) := by linear_combination (-u) * hsa
        _ ≤ Real.sqrt a * Real.sqrt t := by
          apply mul_le_mul_of_nonneg_left hua (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (a * t) ≤ Real.sqrt 2 * X := by
      rw [hX, ← Real.sqrt_mul (by norm_num)]
      apply Real.sqrt_le_sqrt; nlinarith
    have h3 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hX0 : 0 ≤ X := by linarith
    have hua2 : u * a ≤ 3 / 2 * X := by nlinarith
    calc (u + 1) * (2 * u * s * a) ≤ (2 * u) * (2 * u * s * a) := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 * u * s * (u * a) := by ring
      _ ≤ 4 * u * s * (3 / 2 * X) := by
          apply mul_le_mul_of_nonneg_left hua2 (by positivity)
      _ = 6 * u * s * X := by ring
  -- term 2
  have hT2 : (u + 1) * (Real.sqrt (14 * s * Real.log (2 * s * a * m * (m * u)))
        * Real.sqrt (8 * s * a * (m * u))) ≤ 68 * u * s * X := by
    have hL0 : 0 ≤ Real.log (2 * s * a * m * (m * u)) := by
      apply Real.log_nonneg
      have hmu1 : 1 ≤ m * u := by nlinarith
      have : 2 ≤ 2 * s * a * m := by nlinarith
      nlinarith
    rw [← Real.sqrt_mul (by positivity)]
    have h1 : Real.sqrt (14 * s * Real.log (2 * s * a * m * (m * u)) * (8 * s * a * (m * u)))
        ≤ Real.sqrt ((34 * s) ^ 2 * (a * t * ℓ)) := by
      apply Real.sqrt_le_sqrt
      have e1 : 14 * s * Real.log (2 * s * a * m * (m * u)) ≤ 14 * s * (5 * ℓ) :=
        mul_le_mul_of_nonneg_left hL (by positivity)
      have e2 : 8 * s * a * (m * u) ≤ 8 * s * a * (2 * t) :=
        mul_le_mul_of_nonneg_left hmu (by positivity)
      calc 14 * s * Real.log (2 * s * a * m * (m * u)) * (8 * s * a * (m * u))
          ≤ 14 * s * (5 * ℓ) * (8 * s * a * (2 * t)) :=
            mul_le_mul e1 e2 (by positivity) (by nlinarith)
        _ ≤ (34 * s) ^ 2 * (a * t * ℓ) := by
            have : 0 ≤ s * s * (a * t * ℓ) := by
              have : 0 ≤ a * t * ℓ := by nlinarith
              positivity
            nlinarith
    have e3 : Real.sqrt ((34 * s) ^ 2 * (a * t * ℓ)) = 34 * s * X := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [e3] at h1
    have hX0 : 0 ≤ X := by linarith
    have : (u + 1) ≤ 2 * u := by linarith
    calc (u + 1) * Real.sqrt (14 * s * Real.log (2 * s * a * m * (m * u)) * (8 * s * a * (m * u)))
        ≤ (2 * u) * (34 * s * X) := mul_le_mul this h1 (Real.sqrt_nonneg _) (by linarith)
      _ = 68 * u * s * X := by ring
  have hT3 : 2 * u ≤ 2 * u * s * X := by
    have : 1 ≤ s * X := by nlinarith
    nlinarith
  have : (u + 1) * (2 * u * s * a + Real.sqrt (14 * s * Real.log (2 * s * a * m * (m * u)))
        * Real.sqrt (8 * s * a * (m * u))) = (u + 1) * (2 * u * s * a) + (u + 1) *
        (Real.sqrt (14 * s * Real.log (2 * s * a * m * (m * u)))
        * Real.sqrt (8 * s * a * (m * u))) := by ring
  rw [this]
  have hX0 : 0 ≤ u * s * X := by positivity
  nlinarith

/-- Final arithmetic, case `T ≤ τ² A`. -/
lemma PosteriorSamplingRL.Regret.Aux1.arith_small (s a t u m : ℝ) (hs : 1 ≤ s) (ha : 2 ≤ a)
    (hu : 1 ≤ u) (ht1 : 1 ≤ t) (hsmall : t ≤ u ^ 2 * a) (hm : m < t / u + 1) :
    m * u ≤ 100 * u * s * Real.sqrt (a * t * Real.log (s * a * t)) := by
  have hu0 : 0 < u := by linarith
  have hmu : m * u ≤ t + u := by
    have : m * u ≤ (t / u + 1) * u := by nlinarith
    rw [add_mul, div_mul_cancel₀ _ hu0.ne'] at this; linarith
  set ℓ := Real.log (s * a * t) with hℓ
  have hsa2 : 2 ≤ s * a := by nlinarith
  have hsat : 2 ≤ s * a * t := by nlinarith
  have hℓ0 : 1 / 2 ≤ ℓ := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hsat
    linarith
  set X := Real.sqrt (a * t * ℓ) with hX
  have hX1 : 1 ≤ X := by
    rw [hX, Real.one_le_sqrt]
    have hat : 2 ≤ a * t := by nlinarith
    nlinarith
  have h1 : t ≤ u * Real.sqrt (a * t) := by
    rw [← Real.sqrt_sq hu0.le, ← Real.sqrt_mul (by positivity)]
    rw [Real.le_sqrt (by linarith) (by positivity)]
    nlinarith
  have h2 : Real.sqrt (a * t) ≤ Real.sqrt 2 * X := by
    rw [hX, ← Real.sqrt_mul (by norm_num)]
    apply Real.sqrt_le_sqrt; nlinarith
  have h3 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hX0 : 0 ≤ X := by linarith
  have : t ≤ 3 / 2 * u * X := by
    calc t ≤ u * Real.sqrt (a * t) := h1
      _ ≤ u * (Real.sqrt 2 * X) := mul_le_mul_of_nonneg_left h2 hu0.le
      _ ≤ u * (3 / 2 * X) := by
          apply mul_le_mul_of_nonneg_left _ hu0.le
          exact mul_le_mul_of_nonneg_right h3 hX0
      _ = 3 / 2 * u * X := by ring
  have : 1 ≤ s * X := by nlinarith
  nlinarith

theorem solution :
    ∃ C : ℝ, 0 < C ∧
      ∀ (S A τ : ℕ), 1 ≤ S → 1 ≤ A → 1 ≤ τ →
      ∀ (Θ : Type) [MeasurableSpace Θ] (F : MDPFamily S A Θ) (ρ : Fin S → ℝ), IsDist ρ →
      ∀ (f : Measure Θ) (sel : Θ → Policy S A τ), (∀ θ, IsOptimal F θ (sel θ)) → Measurable sel →
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (R : PSRLRun F ρ f sel μ) (T : ℕ),
        ∫ ω, R.regret T ω ∂μ
          ≤ C * τ * S * Real.sqrt ((A : ℝ) * T * Real.log ((S : ℝ) * A * T)) := by
  refine ⟨100, by norm_num, ?_⟩
  intro S A τ hS hA hτ Θ _ F ρ hρ f sel hsel hselm Ω _ μ _ R T
  have hRHS : 0 ≤ (100 : ℝ) * τ * S * Real.sqrt ((A : ℝ) * T * Real.log ((S : ℝ) * A * T)) := by
    positivity
  set m := ⌈(T : ℝ) / τ⌉₊ with hm
  have hreg : ∀ ω, R.regret T ω = ∑ k ∈ Finset.range m, R.Δ k ω := fun ω => rfl
  -- degenerate cases
  by_cases hA1 : A = 1
  · have : ∀ ω, R.regret T ω = 0 := by
      intro ω; rw [hreg]; exact Finset.sum_eq_zero fun k _ => Δ_eq_zero_of_A R hA1 k ω
    simp_rw [this]; simpa using hRHS
  by_cases hT0 : T = 0
  · have : m = 0 := by simp [hm, hT0]
    have : ∀ ω, R.regret T ω = 0 := by intro ω; rw [hreg, this]; simp
    simp_rw [this]; simpa using hRHS
  have hA2 : (2 : ℝ) ≤ A := by exact_mod_cast (show 2 ≤ A by omega)
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hmlt : (m : ℝ) < (T : ℝ) / τ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1 : (1 : ℝ) ≤ m := by
    have : 0 < (T : ℝ) / τ := by positivity
    have : 0 < m := Nat.ceil_pos.mpr this
    exact_mod_cast this
  by_cases hsmall : (T : ℝ) ≤ (τ : ℝ) ^ 2 * A
  · -- trivial bound: regret ≤ m τ
    have hb : ∀ ω, R.regret T ω ≤ m * τ := by
      intro ω; rw [hreg]
      calc ∑ k ∈ Finset.range m, R.Δ k ω ≤ ∑ k ∈ Finset.range m, (τ : ℝ) :=
            Finset.sum_le_sum fun k _ => Δ_le R hρ k ω
        _ = m * τ := by simp
    have hint : ∫ ω, R.regret T ω ∂μ ≤ ∫ _ω, (m : ℝ) * τ ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => by
          rw [hreg]; exact Finset.sum_nonneg fun k _ => Δ_nonneg R hρ hτ hsel k ω)
        (integrable_const _) (Filter.Eventually.of_forall hb)
    rw [integral_const] at hint
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
    refine hint.trans ?_
    have := arith_small S A T τ m hS1 hA2 hτ1 hT1 hsmall hmlt
    linarith
  · push Not at hsmall
    have h2 := theorem2_regret_equivalence S A τ hS hA hτ Θ F ρ hρ f sel hsel hselm Ω μ R m
    have h8 := eq8_regret_width_bound S A τ hS hA hτ Θ F ρ hρ f sel hsel hselm Ω μ R m
    have hw : ∫ ω, ∑ k ∈ Finset.range m, ∑ j : Fin τ,
            min (R.β m k (R.st k j.castSucc ω) (R.act k j ω) ω) 1 ∂μ
        ≤ 2 * (τ : ℝ) * S * A
          + Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((m : ℝ) * τ)))
            * Real.sqrt (8 * (S : ℝ) * A * ((m : ℝ) * τ)) := by
      have := integral_mono_of_nonneg (μ := μ)
        (f := fun ω => ∑ k ∈ Finset.range m, ∑ j : Fin τ,
            min (R.β m k (R.st k j.castSucc ω) (R.act k j ω) ω) 1)
        (Filter.Eventually.of_forall fun ω => Finset.sum_nonneg fun k _ =>
          Finset.sum_nonneg fun j _ => le_min (Real.sqrt_nonneg _) zero_le_one)
        (integrable_const (2 * (τ : ℝ) * S * A
          + Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((m : ℝ) * τ)))
            * Real.sqrt (8 * (S : ℝ) * A * ((m : ℝ) * τ))))
        (Filter.Eventually.of_forall fun ω => width_sum_le R hS hA hτ m ω)
      rw [integral_const] at this
      simpa using this
    have hfin : ∫ ω, R.regret T ω ∂μ ≤ ((τ : ℝ) + 1) * (2 * (τ : ℝ) * S * A
          + Real.sqrt (14 * (S : ℝ) * Real.log (2 * (S : ℝ) * A * m * ((m : ℝ) * τ)))
            * Real.sqrt (8 * (S : ℝ) * A * ((m : ℝ) * τ))) + 2 * τ := by
      have : ∫ ω, R.regret T ω ∂μ = ∫ ω, ∑ k ∈ Finset.range m, R.Δ k ω ∂μ := rfl
      rw [this, h2]
      refine h8.trans ?_
      have : (0 : ℝ) ≤ τ + 1 := by positivity
      nlinarith
    refine hfin.trans ?_
    exact arith_large S A T τ m hS1 hA2 hτ1 hm1 hsmall hmlt
