-- Prove2me | solution 1 for Mandelbrot.quarter_parabolic_frontier
-- status  : ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-11-28T19:50:39.913658+00:00
-- url     : https://prove2.me/submissions/a0992428-f09f-4716-8e86-f4a26f832637

import Definitions.hex_8f.hex_17.Def_mandelbrot_sets

open Topology Set Function Filter Bornology Metric MeasureTheory

theorem solution :
    (1 / 4 : ℂ) ∈ frontier Mandelbrot.mandelbrotSet ∧
      ∃ ζ : ℂ, (fun z ↦ z ^ 2 + 1 / 4) ζ = ζ ∧ deriv (fun z ↦ z ^ 2 + 1 / 4) ζ = 1 := by
  refine ⟨?_, (1 / 2 : ℂ), by norm_num, ?_⟩
  · rw [frontier_eq_closure_inter_closure]
    constructor
    · have hM : (1 / 4 : ℂ) ∈ Mandelbrot.mandelbrotSet := by
        show ¬Tendsto (fun k : ℕ => (fun z : ℂ => z ^ 2 + 1 / 4)^[k] 0) atTop (cobounded ℂ)
        intro hT
        have hb : ∀ k : ℕ,
            0 ≤ (fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 ∧
              (fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 ≤ 1 / 2 := by
          intro k
          induction k with
          | zero =>
            rw [Function.iterate_zero_apply]
            constructor <;> linarith
          | succ n ih =>
            obtain ⟨h0, h1⟩ := ih
            have h2 : ((fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[n] 0) ^ 2 ≤ 1 / 4 := by nlinarith
            rw [Function.iterate_succ_apply']
            constructor
            · linarith [sq_nonneg ((fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[n] 0)]
            · linarith
        have key : ∀ k : ℕ,
            (fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))^[k] 0
              = (((fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 : ℝ) : ℂ) := by
          intro k
          induction k with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            push_cast
            ring
        have hnorm : ∀ k : ℕ, ‖(fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))^[k] 0‖
            = (fun x : ℝ => x ^ 2 + (1 / 4 : ℝ))^[k] 0 := by
          intro k
          rw [key, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb k).1]
        have hS : (Metric.ball (0 : ℂ) 1)ᶜ ∈ cobounded ℂ :=
          Bornology.isBounded_def.1 (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1))
        have hEv := hT.eventually_mem hS
        simp only [Set.mem_compl_iff, Metric.mem_ball, dist_eq_norm, sub_zero, not_lt] at hEv
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hEv
        have h1N : 1 ≤ ‖(fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))^[N] 0‖ := hN N (le_refl N)
        rw [hnorm N] at h1N
        exact absurd h1N (by linarith [(hb N).2])
      exact subset_closure hM
    · have hco : ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [Metric.mem_closure_iff]
      intro eps heps
      have htpos : 0 < eps / 2 := by linarith
      refine ⟨(((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ), ?_, ?_⟩
      · rw [Set.mem_compl_iff]
        show ¬ ¬ Tendsto
            (fun k : ℕ => (fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0)
            atTop (cobounded ℂ)
        rw [not_not]
        have hstep : ∀ x : ℝ, x ^ 2 + 1 / 4 ≥ x := fun x => by
          nlinarith [sq_nonneg (x - 1 / 2)]
        have hge : ∀ k : ℕ,
            (k : ℝ) * (eps / 2) ≤ (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 := by
          intro k
          induction k with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            have hsplit : ((n + 1 : ℕ) : ℝ) * (eps / 2) = (n : ℝ) * (eps / 2) + eps / 2 := by
              rw [Nat.cast_add]
              ring
            linarith [hstep ((fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[n] 0), ih, hsplit]
        have key : ∀ k : ℕ,
            (fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0
              = (((fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 : ℝ) : ℂ) := by
          intro k
          induction k with
          | zero => rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
            push_cast
            ring
        have hnorm : ∀ k : ℕ,
            ‖(fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0‖
              = (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 := by
          intro k
          have hk0 : 0 ≤ (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 := by
            have hk1 : 0 ≤ (k : ℝ) * (eps / 2) := mul_nonneg (Nat.cast_nonneg k) htpos.le
            have := hge k
            linarith
          rw [key, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk0]
        have hT2 : Tendsto
            (fun k : ℕ => ‖(fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0‖)
            atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro y
          obtain ⟨n, hn⟩ := exists_nat_gt (y / (eps / 2))
          refine ⟨n + 1, fun a ha => ?_⟩
          have hna : ((n : ℝ) + 1) ≤ (a : ℝ) := by exact_mod_cast ha
          have hsplit : ((n : ℝ) + 1) * (eps / 2) = (n : ℝ) * (eps / 2) + eps / 2 := by ring
          have hy : y / (eps / 2) * (eps / 2) < (n : ℝ) * (eps / 2) :=
            mul_lt_mul_of_pos_right hn htpos
          have h3 : y / (eps / 2) * (eps / 2) = y := div_mul_cancel₀ y (ne_of_gt htpos)
          have hchain : ((n : ℝ) + 1) * (eps / 2) ≤ (a : ℝ) * (eps / 2) :=
            mul_le_mul_of_nonneg_right hna htpos.le
          have hnorma := hnorm a
          have hgea := hge a
          linarith [hnorma, hgea, hy, h3, hsplit, hchain]
        rw [Filter.tendsto_iff_forall_eventually_mem]
        intro s hs
        obtain ⟨r, hr1, hsub⟩ := (Bornology.IsCobounded.compl hs).subset_ball_lt 1 (0 : ℂ)
        obtain ⟨n, hn⟩ := exists_nat_gt (r / (eps / 2))
        have hnn : r < ((n : ℝ) * (eps / 2)) := by
          have h4 := mul_lt_mul_of_pos_right hn htpos
          have h5 : r / (eps / 2) * (eps / 2) = r := div_mul_cancel₀ r (ne_of_gt htpos)
          linarith
        refine Filter.eventually_atTop.2 ⟨n, fun k hk => ?_⟩
        have hnk : ((n : ℝ) * (eps / 2)) ≤ ((k : ℝ) * (eps / 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) htpos.le
        have hnb : r < (fun x : ℝ => x ^ 2 + (1 / 4 + eps / 2))^[k] 0 :=
          by linarith [hnorm k, hge k, hnk, hnn]
        have hnotin : (fun z : ℂ => z ^ 2 + (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ))^[k] 0 ∉
            Metric.ball (0 : ℂ) r := by
          rw [Metric.mem_ball, dist_eq_norm, sub_zero, hnorm k]
          exact not_lt.2 hnb.le
        by_contra hc
        exact hnotin (hsub hc)
      · have hdist : dist ((1 / 4 : ℂ)) (((1 / 4 : ℝ) + eps / 2 : ℝ) : ℂ) = eps / 2 := by
          rw [dist_eq_norm, ← hco, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]
          norm_num
        rw [hdist]
        linarith
  · have hpow := hasDerivAt_pow 2 (1 / 2 : ℂ)
    have hadd : HasDerivAt (fun z : ℂ => z ^ 2 + (1 / 4 : ℂ))
        ((2 : ℂ) * (1 / 2 : ℂ) ^ 1) (1 / 2 : ℂ) := (hasDerivAt_add_const_iff (1 / 4 : ℂ)).2 hpow
    rw [hadd.deriv]
    norm_num
