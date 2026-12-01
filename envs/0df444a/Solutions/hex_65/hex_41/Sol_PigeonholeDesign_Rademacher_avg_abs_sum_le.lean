-- Prove2me | solution 1 for PigeonholeDesign.Rademacher.avg_abs_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:57:56.217877+00:00
-- url     : https://prove2.me/submissions/5d82f4ba-9cbd-47c9-8062-5c0420af7f64

import Mathlib

namespace RademacherAux

/-- the sign of a coin: `false ↦ 1`, `true ↦ -1` -/
noncomputable def sg (b : Bool) : ℝ := if b then -1 else 1

lemma sum_exp_eq {T : ℕ} (A : Finset (Fin T)) (l : ℝ) :
    ∑ coin : Fin T → Bool, Real.exp (l * ∑ t ∈ A, sg (coin t)) =
      2 ^ T * Real.cosh l ^ A.card := by
  have h1 : ∀ coin : Fin T → Bool, Real.exp (l * ∑ t ∈ A, sg (coin t)) =
      ∏ t, (if t ∈ A then Real.exp (l * sg (coin t)) else 1) := by
    intro coin
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  have h2 := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
    (fun t b => if t ∈ A then Real.exp (l * sg b) else 1)
  rw [Fintype.piFinset_univ] at h2
  rw [h2]
  have h3 : ∀ t : Fin T, ∑ b ∈ (Finset.univ : Finset Bool),
      (if t ∈ A then Real.exp (l * sg b) else 1) = 2 * (if t ∈ A then Real.cosh l else 1) := by
    intro t
    split_ifs
    · simp [sg, Real.cosh_eq]; ring
    · simp
  simp_rw [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma exp_abs_le (y l : ℝ) : Real.exp (l * |y|) ≤ Real.exp (l * y) + Real.exp (-(l * y)) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(l * y))]
  · rw [abs_of_nonpos h, mul_neg]; linarith [Real.exp_pos (l * y)]

end RademacherAux

open RademacherAux in
theorem solution {T : ℕ} (𝒜 : Finset (Finset (Fin T))) (s : ℕ)
    (hs : ∀ A ∈ 𝒜, A.card ≤ s) (f : (Fin T → Bool) → Finset (Fin T)) (hf : ∀ coin, f coin ∈ 𝒜) :
    (∑ coin : Fin T → Bool, |∑ t ∈ f coin, (if coin t then (-1 : ℝ) else 1)|) / 2 ^ T ≤
      Real.sqrt (2 * s * Real.log (2 * 𝒜.card)) := by
  have hne : 𝒜.Nonempty := ⟨f (fun _ => false), hf _⟩
  have hcard : (1 : ℝ) ≤ 𝒜.card := by exact_mod_cast Finset.card_pos.2 hne
  set N : ℝ := 2 ^ T with hN
  have hNpos : 0 < N := by positivity
  set g : (Fin T → Bool) → ℝ := fun coin => |∑ t ∈ f coin, sg (coin t)| with hg
  change (∑ coin, g coin) / N ≤ _
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · -- all sets are empty
    have : ∀ coin, g coin = 0 := by
      intro coin
      have := hs _ (hf coin); rw [hs0, Nat.le_zero, Finset.card_eq_zero] at this
      simp [g, this]
    simp [this]; positivity
  set L := Real.log (2 * 𝒜.card) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hspos : (0 : ℝ) < s := by exact_mod_cast hs0
  set l := Real.sqrt (2 * L / s) with hl
  have hlpos : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * L / s := Real.sq_sqrt (by positivity)
  -- exponential moment
  have hmom : ∑ coin : Fin T → Bool, Real.exp (l * g coin) ≤
      N * (2 * 𝒜.card * Real.exp (l ^ 2 / 2 * s)) := by
    have step1 : ∀ coin, Real.exp (l * g coin) ≤ ∑ A ∈ 𝒜,
        (Real.exp (l * ∑ t ∈ A, sg (coin t)) + Real.exp ((-l) * ∑ t ∈ A, sg (coin t))) := by
      intro coin
      refine (exp_abs_le _ l).trans ?_
      simp only [neg_mul]
      exact Finset.single_le_sum (f := fun A => Real.exp (l * ∑ t ∈ A, sg (coin t)) +
        Real.exp (-(l * ∑ t ∈ A, sg (coin t))))
        (fun A _ => by positivity) (hf coin)
    refine (Finset.sum_le_sum (fun coin _ => step1 coin)).trans ?_
    rw [Finset.sum_comm]
    have hc : ∀ A ∈ 𝒜, Real.cosh l ^ A.card ≤ Real.exp (l ^ 2 / 2 * s) := by
      intro A hA
      calc Real.cosh l ^ A.card ≤ Real.cosh l ^ s :=
            pow_le_pow_right₀ (Real.one_le_cosh l) (hs A hA)
        _ ≤ Real.exp (l ^ 2 / 2) ^ s :=
            pow_le_pow_left₀ (Real.cosh_pos l).le (Real.cosh_le_exp_half_sq l) s
        _ = Real.exp (l ^ 2 / 2 * s) := by rw [← Real.exp_nat_mul]; ring_nf
    calc ∑ A ∈ 𝒜, ∑ coin : Fin T → Bool, (Real.exp (l * ∑ t ∈ A, sg (coin t)) +
          Real.exp ((-l) * ∑ t ∈ A, sg (coin t)))
        = ∑ A ∈ 𝒜, (N * Real.cosh l ^ A.card + N * Real.cosh l ^ A.card) := by
          apply Finset.sum_congr rfl; intro A _
          rw [Finset.sum_add_distrib, sum_exp_eq, sum_exp_eq, Real.cosh_neg]
      _ ≤ ∑ A ∈ 𝒜, (N * Real.exp (l ^ 2 / 2 * s) + N * Real.exp (l ^ 2 / 2 * s)) := by
          apply Finset.sum_le_sum; intro A hA
          have := hc A hA
          nlinarith
      _ = N * (2 * 𝒜.card * Real.exp (l ^ 2 / 2 * s)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Jensen
  have hjensen : Real.exp (l * ((∑ coin, g coin) / N)) ≤
      (∑ coin : Fin T → Bool, Real.exp (l * g coin)) / N := by
    have hw : ∑ _coin : Fin T → Bool, (1 / N) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      rw [hN]; push_cast; field_simp
    have := (convexOn_exp).map_sum_le (t := Finset.univ) (w := fun _ => 1 / N)
      (p := fun coin => l * g coin) (fun _ _ => by positivity) hw (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at this
    have e1 : l * ((∑ coin, g coin) / N) = ∑ coin, 1 / N * (l * g coin) := by
      rw [Finset.sum_div, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro c _; ring
    have e2 : (∑ coin : Fin T → Bool, Real.exp (l * g coin)) / N =
        ∑ coin, 1 / N * Real.exp (l * g coin) := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro c _; ring
    rw [e1, e2]; exact this
  have hfinal : l * ((∑ coin, g coin) / N) ≤ L + l ^ 2 / 2 * s := by
    have h1 : Real.exp (l * ((∑ coin, g coin) / N)) ≤ 2 * 𝒜.card * Real.exp (l ^ 2 / 2 * s) := by
      refine hjensen.trans ?_
      rw [div_le_iff₀ hNpos]; linarith
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h2
    linarith
  rw [hl2] at hfinal
  have hLs : L + 2 * L / s / 2 * s = 2 * L := by field_simp; ring
  rw [hLs] at hfinal
  -- (Σ g)/N ≤ 2L / l = sqrt(2 s L)
  have hgoal : (∑ coin, g coin) / N ≤ 2 * L / l := by
    rw [le_div_iff₀ hlpos]; linarith
  refine hgoal.trans (le_of_eq ?_)
  rw [hl, div_eq_iff (Real.sqrt_pos.2 (by positivity)).ne', ← Real.sqrt_mul (by positivity)]
  rw [show 2 * (s : ℝ) * L * (2 * L / s) = (2 * L) ^ 2 by field_simp]
  rw [Real.sqrt_sq (by positivity)]
