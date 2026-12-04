-- Prove2me | solution 1 for TrustIPM.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T17:23:28.142652+00:00
-- url     : https://prove2.me/submissions/aa3f050d-ffa2-4bb1-9b45-68d02f89a5be

import Mathlib
import Definitions.hex_74.hex_b7.Def_TrustIPM_IsTakeStep
import Theorems.hex_07.hex_59.Thm_TrustIPM_lemma_10
import Theorems.hex_a5.hex_a6.Thm_TrustIPM_lemma_11
open scoped InnerProductSpace RealInnerProductSpace

open TrustIPM

private lemma exists_trDirection {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (μ L₁ η : ℝ) (x : E n) (hr : 0 ≤ trRadius a μ L₁ η x) :
    ∃ d : E n, IsTRDirection f a μ L₁ η x d := by
  have hcomp : IsCompact (Metric.closedBall (0 : E n) (trRadius a μ L₁ η x)) :=
    isCompact_closedBall 0 _
  have hne : (Metric.closedBall (0 : E n) (trRadius a μ L₁ η x)).Nonempty :=
    ⟨0, by simp [hr]⟩
  have hcont : Continuous (model f a μ x) := by
    unfold model trsModel
    exact (continuous_const.mul ((hess (barrier f a μ) x).continuous.inner continuous_id)).add
      (continuous_const.inner continuous_id)
  obtain ⟨d, hd_mem, hd_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨d, hd_mem, hd_min⟩

private lemma exists_run {n m : ℕ} (f : E n → ℝ) (a : Fin m → E n → ℝ)
    (μ L₁ η : ℝ) (x₀ : E n) (hη : 0 ≤ η) :
    ∃ (xs ds : ℕ → E n) (ys : ℕ → Fin m → ℝ), IsRun f a μ L₁ η x₀ xs ds ys := by
  have hr_nn : ∀ x : E n, 0 ≤ trRadius a μ L₁ η x := by
    intro x
    unfold trRadius
    positivity
  have hdir : ∀ x : E n, ∃ d : E n, IsTRDirection f a μ L₁ η x d :=
    fun x => exists_trDirection f a μ L₁ η x (hr_nn x)
  classical
  let pick : E n → E n := fun x => Classical.choose (hdir x)
  have hpick : ∀ x, IsTRDirection f a μ L₁ η x (pick x) :=
    fun x => Classical.choose_spec (hdir x)
  let stepX : E n → E n := fun x => x + stepSize a η x (pick x) • pick x
  let xs : ℕ → E n := fun k => Nat.iterate stepX k x₀
  let ds : ℕ → E n := fun k => pick (xs k)
  let ys : ℕ → Fin m → ℝ := fun k =>
    centralDual a μ (xs k) + stepSize a η (xs k) (ds k) • dualDir a μ (xs k) (ds k)
  refine ⟨xs, ds, ys, rfl, ?_⟩
  intro k
  refine ⟨hpick (xs k), ?_, rfl⟩
  exact Function.iterate_succ_apply' stepX k x₀

theorem solution :
    ∃ C : ℝ, ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (f : E n → ℝ) (a : Fin m → E n → ℝ) (L₁ L₂ μ τl : ℝ) (x₀ : E n),
        Assumption1 f a L₁ L₂ → Assumption2 f a μ x₀ → Assumption3 L₁ L₂ μ τl → 0 < τl →
        (∃ (xs ds : ℕ → E n) (ys : ℕ → Fin m → ℝ),
            IsRun f a μ L₁ (1 / 50 * (τl ^ 2 * μ / L₁) ^ ((1 : ℝ) / 4)) x₀ xs ds ys) ∧
        ∀ (xs ds : ℕ → E n) (ys : ℕ → Fin m → ℝ),
          IsRun f a μ L₁ (1 / 50 * (τl ^ 2 * μ / L₁) ^ ((1 : ℝ) / 4)) x₀ xs ds ys →
          ∃ k : ℕ,
            (k : ℝ) + 1 ≤ C * (1 + (barrier f a μ x₀ - barrierInf f a μ) / μ *
              (L₁ / (μ * τl ^ 2)) ^ ((3 : ℝ) / 4)) ∧
            SIP1 f a μ τl (tauC L₁ μ τl) (xs (k + 1)) (ys k) ∧
            SIP2 f a μ (tauC L₁ μ τl) L₁ (xs (k + 1)) (ys k) := by
  refine ⟨750000, ?_⟩
  intro n m hn hm f a L₁ L₂ μ τl x₀ hA1 hA2 hA3 hτl
  have hL₁ : 0 < L₁ := hA1.1
  have hμ : 0 < μ := hA2.1
  set t : ℝ := τl ^ 2 * μ / L₁
  have ht_pos : 0 < t := by positivity
  have ht_le_one : t ≤ 1 := by
    have hτc_le : tauC L₁ μ τl ≤ 1 := hA3.2.1
    unfold tauC at hτc_le
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hτc_le 2
    rw [Real.sq_sqrt (le_of_lt ht_pos)] at hsq
    simpa [t] using hsq
  set η : ℝ := 1 / 50 * t ^ ((1 : ℝ) / 4)
  have hη_pos : 0 < η := by positivity
  have hη_le_50 : η ≤ 1 / 50 := by
    have h1 : t ^ ((1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one (le_of_lt ht_pos) ht_le_one (by norm_num)
    unfold η
    linarith
  have hη_le_5 : η ≤ 1 / 5 := by linarith
  refine ⟨exists_run f a μ L₁ η x₀ (le_of_lt hη_pos), ?_⟩
  intro xs ds ys hrun
  -- Every iterate is strictly feasible by induction via Lemma 10
  have hfeas : ∀ k, xs k ∈ feasibleSet a := by
    intro k
    induction k with
    | zero => rw [hrun.1]; exact hA2.2.2
    | succ k ih =>
      have h10 := TrustIPM.lemma_10 hn hm f a L₁ L₂ μ τl η (xs k) (ds k) (xs (k + 1)) (ys k)
        hA1 hA3 ih (le_of_lt hη_pos) hη_le_5 (hrun.2 k)
      exact h10.1 (right_mem_segment ℝ (xs k) (xs (k + 1)))
  -- Progress inequalities from Lemma 10
  have hstep_gen : ∀ k, barrier f a μ (xs (k + 1)) - barrier f a μ (xs k) ≤ 7 / 3 * μ * η ^ 3 := by
    intro k
    have h10 := TrustIPM.lemma_10 hn hm f a L₁ L₂ μ τl η (xs k) (ds k) (xs (k + 1)) (ys k)
      hA1 hA3 (hfeas k) (le_of_lt hη_pos) hη_le_5 (hrun.2 k)
    have hr_nn : 0 ≤ trRadius a μ L₁ η (xs k) := by unfold trRadius; positivity
    have h0mem : (0 : E n) ∈ Metric.closedBall 0 (trRadius a μ L₁ η (xs k)) := by simp [hr_nn]
    have hm0 : model f a μ (xs k) (ds k) ≤ 0 := by
      have hle := (hrun.2 k).1.2 h0mem
      simpa [model, trsModel] using hle
    have hmax0 : max (model f a μ (xs k) (ds k)) (-(η ^ 2 * μ) / 3) ≤ 0 :=
      max_le hm0 (by nlinarith [sq_nonneg η])
    linarith [h10.2]
  have hstep_big : ∀ k, model f a μ (xs k) (ds k) < -5 * η ^ 3 * μ →
      barrier f a μ (xs (k + 1)) - barrier f a μ (xs k) ≤ -(8 / 3) * μ * η ^ 3 := by
    intro k hlt
    have h10 := TrustIPM.lemma_10 hn hm f a L₁ L₂ μ τl η (xs k) (ds k) (xs (k + 1)) (ys k)
      hA1 hA3 (hfeas k) (le_of_lt hη_pos) hη_le_5 (hrun.2 k)
    have hη_sq : -(η ^ 2 * μ) / 3 ≤ -5 * η ^ 3 * μ := by
      have h1 : 15 * η ≤ 1 := by linarith
      have h2 : 0 ≤ η ^ 2 * μ := by positivity
      nlinarith
    have hmax : max (model f a μ (xs k) (ds k)) (-(η ^ 2 * μ) / 3) ≤ -5 * η ^ 3 * μ :=
      max_le (le_of_lt hlt) hη_sq
    linarith [h10.2]
  -- Algebraic identity linking η^3 and (L₁ / (μ * τl^2))^(3/4)
  have hη3_mul : η ^ 3 * (L₁ / (μ * τl ^ 2)) ^ ((3 : ℝ) / 4) = 1 / 125000 := by
    have ht_inv : L₁ / (μ * τl ^ 2) = t⁻¹ := by
      unfold t
      field_simp [ne_of_gt hL₁, ne_of_gt hμ, ne_of_gt hτl]
    rw [ht_inv, Real.inv_rpow (le_of_lt ht_pos)]
    unfold η
    rw [mul_pow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 4)) 3, ← Real.rpow_mul (le_of_lt ht_pos)]
    have hexp : ((1 : ℝ) / 4) * (3 : ℕ) = (3 : ℝ) / 4 := by norm_num
    rw [hexp]
    have hne : t ^ ((3 : ℝ) / 4) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht_pos _)
    field_simp [hne]
    norm_num
  have hgap_nn : 0 ≤ barrier f a μ x₀ - barrierInf f a μ := by
    have hle : barrierInf f a μ ≤ barrier f a μ x₀ :=
      csInf_le hA2.2.1 ⟨x₀, hA2.2.2, rfl⟩
    linarith
  set R : ℝ := (barrier f a μ x₀ - barrierInf f a μ) / μ * (L₁ / (μ * τl ^ 2)) ^ ((3 : ℝ) / 4)
  have hR_nn : 0 ≤ R := by
    have : 0 ≤ (L₁ / (μ * τl ^ 2)) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (by positivity) _
    positivity
  set M : ℕ := Nat.floor (375000 * R) + 1
  -- Show there exists j < M where both 2*j and 2*j+1 have small model decrease
  have hex : ∃ j < M,
      -5 * η ^ 3 * μ ≤ model f a μ (xs (2 * j)) (ds (2 * j)) ∧
      -5 * η ^ 3 * μ ≤ model f a μ (xs (2 * j + 1)) (ds (2 * j + 1)) := by
    by_contra hall
    push Not at hall
    have hpair : ∀ j < M,
        (1 / 3) * μ * η ^ 3 ≤ barrier f a μ (xs (2 * j)) - barrier f a μ (xs (2 * (j + 1))) := by
      intro j hj
      by_cases h1 : -5 * η ^ 3 * μ ≤ model f a μ (xs (2 * j)) (ds (2 * j))
      · have h2 : model f a μ (xs (2 * j + 1)) (ds (2 * j + 1)) < -5 * η ^ 3 * μ := hall j hj h1
        have ha := hstep_gen (2 * j)
        have hb := hstep_big (2 * j + 1) h2
        have heq : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
        rw [heq]
        linarith
      · push Not at h1
        have ha := hstep_big (2 * j) h1
        have hb := hstep_gen (2 * j + 1)
        have heq : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
        rw [heq]
        linarith
    have hsum_le : (M : ℝ) * ((1 / 3) * μ * η ^ 3) ≤
        barrier f a μ x₀ - barrier f a μ (xs (2 * M)) := by
      have htele : ∑ j ∈ Finset.range M,
          (barrier f a μ (xs (2 * j)) - barrier f a μ (xs (2 * (j + 1)))) =
          barrier f a μ (xs 0) - barrier f a μ (xs (2 * M)) := by
        have h := Finset.sum_range_sub' (fun j => barrier f a μ (xs (2 * j))) M
        simpa using h
      have hsum_lb : (M : ℝ) * ((1 / 3) * μ * η ^ 3) ≤
          ∑ j ∈ Finset.range M,
            (barrier f a μ (xs (2 * j)) - barrier f a μ (xs (2 * (j + 1)))) := by
        calc (M : ℝ) * ((1 / 3) * μ * η ^ 3)
            = ∑ _j ∈ Finset.range M, ((1 / 3) * μ * η ^ 3) := by simp
          _ ≤ ∑ j ∈ Finset.range M,
                (barrier f a μ (xs (2 * j)) - barrier f a μ (xs (2 * (j + 1)))) :=
              Finset.sum_le_sum (fun j hj => hpair j (Finset.mem_range.mp hj))
      rw [htele, hrun.1] at hsum_lb
      exact hsum_lb
    have hinf_le : barrierInf f a μ ≤ barrier f a μ (xs (2 * M)) :=
      csInf_le hA2.2.1 ⟨xs (2 * M), hfeas (2 * M), rfl⟩
    have hM_gt : 375000 * R < (M : ℝ) := by
      unfold M
      exact_mod_cast Nat.lt_floor_add_one (375000 * R)
    have hcoeff_pos : 0 < (1 / 3) * μ * η ^ 3 := by positivity
    have hstrict : (375000 * R) * ((1 / 3) * μ * η ^ 3) < (M : ℝ) * ((1 / 3) * μ * η ^ 3) :=
      mul_lt_mul_of_pos_right hM_gt hcoeff_pos
    have hlhs : (375000 * R) * ((1 / 3) * μ * η ^ 3) = barrier f a μ x₀ - barrierInf f a μ := by
      unfold R
      have h1 : (375000 * ((barrier f a μ x₀ - barrierInf f a μ) / μ *
          (L₁ / (μ * τl ^ 2)) ^ ((3 : ℝ) / 4))) * ((1 / 3) * μ * η ^ 3) =
          125000 * (barrier f a μ x₀ - barrierInf f a μ) *
            (η ^ 3 * (L₁ / (μ * τl ^ 2)) ^ ((3 : ℝ) / 4)) := by
        field_simp [ne_of_gt hμ]
        ring
      rw [h1, hη3_mul]
      ring
    linarith
  obtain ⟨j, hjM, hm1, hm2⟩ := hex
  refine ⟨2 * j, ?_, ?_⟩
  · have hj_le : j ≤ Nat.floor (375000 * R) := by omega
    have hj_real : (j : ℝ) ≤ 375000 * R :=
      le_trans (Nat.cast_le.mpr hj_le) (Nat.floor_le (by positivity))
    push_cast
    linarith
  · have h11 := TrustIPM.lemma_11 hn hm f a L₁ L₂ μ τl η (xs (2 * j)) (ds (2 * j))
      (xs (2 * j + 1)) (ys (2 * j)) hA1 hA3 hτl (hfeas (2 * j)) hη_pos le_rfl
      (hrun.2 (2 * j)) hm1
    exact ⟨h11.1, h11.2 (ds (2 * j + 1)) (hrun.2 (2 * j + 1)).1 hm2⟩
