-- Prove2me | solution 1 for CondBasedProd.hjb_well_posed
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T05:58:55.820751+00:00
-- url     : https://prove2.me/submissions/6e7e9243-1a8f-498f-8227-57217f965479

import Mathlib
import Definitions.hex_fb.hex_84.Def_CondBasedProd_IsHJBSolution

open Set Filter MeasureTheory
open scoped Topology

namespace CondBasedProdHJB

open CondBasedProd

/-! ### 1. The HJB Hamiltonian `H(y) = max_{s ∈ [0, s̄]} (r(s) - f(s) y)` -/

private noncomputable def ham (M : Model) (y : ℝ) : ℝ :=
  sSup ((fun s => M.r s - M.f s * y) '' Icc 0 M.sbar)

private lemma f_nonneg_le {M : Model} {s : ℝ} (hs : s ∈ Icc 0 M.sbar) :
    0 ≤ M.f s ∧ M.f s ≤ M.f M.sbar := by
  have h0 : (0 : ℝ) ∈ Icc 0 M.sbar := ⟨le_rfl, M.sbar_pos.le⟩
  have h1 : M.sbar ∈ Icc 0 M.sbar := ⟨M.sbar_pos.le, le_rfl⟩
  exact ⟨by rw [← M.f_zero]; exact M.f_mono h0 hs hs.1, M.f_mono hs h1 hs.2⟩

private lemma isGreatest_ham (M : Model) (lam d : ℝ) :
    IsGreatest ((fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar) (ham M (lam * d)) := by
  have hne : (Icc 0 M.sbar).Nonempty := ⟨0, le_rfl, M.sbar_pos.le⟩
  have hcont : ContinuousOn (fun s => M.r s - M.f s * (lam * d)) (Icc 0 M.sbar) :=
    M.r_cont.sub (M.f_cont.mul continuousOn_const)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hgr : IsGreatest ((fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar)
      (M.r s₀ - M.f s₀ * (lam * d)) :=
    ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩
  have heq : ham M (lam * d) = M.r s₀ - M.f s₀ * (lam * d) := hgr.csSup_eq
  have himg : (fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar =
      (fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar := by
    congr 1; ext s; ring
  rw [himg, heq]
  exact hgr

private lemma ham_abs_sub_le (M : Model) (y₁ y₂ : ℝ) :
    |ham M y₁ - ham M y₂| ≤ M.f M.sbar * |y₁ - y₂| := by
  have hstep : ∀ a b : ℝ, ham M a - ham M b ≤ M.f M.sbar * |a - b| := fun a b => by
    have hgr_a := isGreatest_ham M 1 a
    have hgr_b := isGreatest_ham M 1 b
    simp only [one_mul] at hgr_a hgr_b
    obtain ⟨s, hs, hsa⟩ := hgr_a.1
    have hsb : M.r s - M.f s * b ≤ ham M b := hgr_b.2 ⟨s, hs, rfl⟩
    have hf := f_nonneg_le hs
    have hdiff : M.r s - M.f s * a - (M.r s - M.f s * b) = M.f s * (b - a) := by ring
    have hmul : M.f s * (b - a) ≤ M.f M.sbar * |a - b| :=
      calc M.f s * (b - a) ≤ M.f s * |b - a| := mul_le_mul_of_nonneg_left (le_abs_self _) hf.1
        _ = M.f s * |a - b| := by rw [abs_sub_comm]
        _ ≤ M.f M.sbar * |a - b| := mul_le_mul_of_nonneg_right hf.2 (abs_nonneg _)
    linarith
  have h1 := hstep y₁ y₂
  have h2 := hstep y₂ y₁
  rw [abs_sub_comm y₂ y₁] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma continuous_ham (M : Model) : Continuous (ham M) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨M.f M.sbar, (f_nonneg_le ⟨M.sbar_pos.le, le_rfl⟩).1⟩)
    fun y₁ y₂ => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq]
  exact ham_abs_sub_le M y₁ y₂

/-! ### 2. Global 1D ODE Existence via Picard Iteration -/

private lemma exists_ode_solution (M : Model) {lam : ℝ} (hlam : 0 ≤ lam)
    (y₀ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = y₀ ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt u (ham M (lam * (u t - g t))) (Ici 0) t := by
  set L : ℝ := lam * M.f M.sbar
  have hL_nn : 0 ≤ L := mul_nonneg hlam (f_nonneg_le ⟨M.sbar_pos.le, le_rfl⟩).1
  have hH_lip : ∀ a b : ℝ, |ham M (lam * a) - ham M (lam * b)| ≤ L * |a - b| := fun a b => by
    calc |ham M (lam * a) - ham M (lam * b)|
        ≤ M.f M.sbar * |lam * a - lam * b| := ham_abs_sub_le M _ _
      _ = L * |a - b| := by rw [← mul_sub, abs_mul, abs_of_nonneg hlam]; dsimp only [L]; ring
  let pic : ℕ → ℝ → ℝ := Nat.rec (fun _ => y₀) fun _ prev t =>
    y₀ + ∫ s in (0 : ℝ)..t, ham M (lam * (prev s - g s))
  have hpic_cont : ∀ n, Continuous (pic n) := by
    intro n; induction n with
    | zero => exact continuous_const
    | succ n ih =>
      have hbody : Continuous (fun s => ham M (lam * (pic n s - g s))) :=
        (continuous_ham M).comp (continuous_const.mul (ih.sub hg))
      exact continuous_const.add
        (intervalIntegral.continuous_primitive (fun a b => hbody.intervalIntegrable a b) 0)
  have hpic_zero : ∀ n, pic n 0 = y₀ := by
    intro n; cases n with
    | zero => rfl
    | succ n => simp [pic]
  -- Picard contraction bound on `[0, T]` for every `T ≥ 0`
  have hpic_bound : ∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 ≤ C ∧
      ∀ n : ℕ, ∀ t ∈ Icc 0 T, |pic (n + 1) t - pic n t| ≤ C * (L * t) ^ n / (n.factorial : ℝ) := by
    intro T hT
    have hdiff_cont : ContinuousOn (fun t => |pic 1 t - pic 0 t|) (Icc 0 T) :=
      ((hpic_cont 1).sub (hpic_cont 0)).abs.continuousOn
    obtain ⟨t₀, ht₀, ht₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hT⟩ hdiff_cont
    set C : ℝ := |pic 1 t₀ - pic 0 t₀|
    refine ⟨C, abs_nonneg _, fun n => ?_⟩
    induction n with
    | zero =>
      intro t ht; simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact ht₀_max ht
    | succ n ih =>
      intro t ht
      have hbody_n1 : Continuous (fun s => ham M (lam * (pic (n + 1) s - g s))) :=
        (continuous_ham M).comp (continuous_const.mul ((hpic_cont (n + 1)).sub hg))
      have hbody_n : Continuous (fun s => ham M (lam * (pic n s - g s))) :=
        (continuous_ham M).comp (continuous_const.mul ((hpic_cont n).sub hg))
      have hstep_eq : pic (n + 2) t - pic (n + 1) t =
          ∫ s in (0 : ℝ)..t, (ham M (lam * (pic (n + 1) s - g s)) - ham M (lam * (pic n s - g s))) := by
        change (y₀ + ∫ s in (0 : ℝ)..t, ham M (lam * (pic (n + 1) s - g s))) -
          (y₀ + ∫ s in (0 : ℝ)..t, ham M (lam * (pic n s - g s))) = _
        rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hbody_n1.intervalIntegrable _ _) (hbody_n.intervalIntegrable _ _)]
      rw [hstep_eq]
      have hnorm_le : |∫ s in (0 : ℝ)..t, (ham M (lam * (pic (n + 1) s - g s)) - ham M (lam * (pic n s - g s)))| ≤
          ∫ s in (0 : ℝ)..t, |ham M (lam * (pic (n + 1) s - g s)) - ham M (lam * (pic n s - g s))| := by
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
          (f := fun s => ham M (lam * (pic (n + 1) s - g s)) - ham M (lam * (pic n s - g s))) ht.1
        simpa [Real.norm_eq_abs] using h1
      have hrhs_cont : Continuous (fun s => L * (C * (L * s) ^ n / (n.factorial : ℝ))) := by
        fun_prop
      have hmono : ∫ s in (0 : ℝ)..t, |ham M (lam * (pic (n + 1) s - g s)) - ham M (lam * (pic n s - g s))| ≤
          ∫ s in (0 : ℝ)..t, L * (C * (L * s) ^ n / (n.factorial : ℝ)) := by
        refine intervalIntegral.integral_mono_on ht.1
          ((hbody_n1.sub hbody_n).abs.intervalIntegrable _ _) (hrhs_cont.intervalIntegrable _ _) fun s hs => ?_
        have h1 : |ham M (lam * (pic (n + 1) s - g s)) - ham M (lam * (pic n s - g s))| ≤
            L * |pic (n + 1) s - pic n s| := by
          have hsub : (pic (n + 1) s - g s) - (pic n s - g s) = pic (n + 1) s - pic n s := by ring
          simpa [hsub] using hH_lip (pic (n + 1) s - g s) (pic n s - g s)
        exact h1.trans (mul_le_mul_of_nonneg_left (ih s ⟨hs.1, hs.2.trans ht.2⟩) hL_nn)
      have hcalc : ∫ s in (0 : ℝ)..t, L * (C * (L * s) ^ n / (n.factorial : ℝ)) =
          C * (L * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        have hrew : (fun s : ℝ => L * (C * (L * s) ^ n / (n.factorial : ℝ))) =
            fun s => (C * L ^ (n + 1) / (n.factorial : ℝ)) * s ^ n := by
          ext s; rw [mul_pow, pow_succ]; ring
        rw [hrew, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), show ((n : ℝ) + 1) ≠ 0 by positivity]
        ring
      exact (hnorm_le.trans hmono).trans_eq hcalc
  -- Uniform Cauchyness on `[0, T]` for every `T ≥ 0`
  have hcauchy_unif : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      |pic m t - pic n t| < ε := by
    intro T hT ε hε
    obtain ⟨C, hC_nn, hC⟩ := hpic_bound T hT
    have hsum : Summable (fun n : ℕ => C * (L * T) ^ n / (n.factorial : ℝ)) := by
      have h1 := (Real.summable_pow_div_factorial (L * T)).mul_left C
      simpa [mul_div_assoc] using h1
    have htail : Tendsto (fun N : ℕ => ∑' k : ℕ, C * (L * T) ^ (N + k) / ((N + k).factorial : ℝ)) atTop (𝓝 0) := by
      have htsum : ∀ N, ∑' k : ℕ, C * (L * T) ^ (N + k) / ((N + k).factorial : ℝ) =
          (∑' k : ℕ, C * (L * T) ^ k / (k.factorial : ℝ)) -
          ∑ k ∈ Finset.range N, C * (L * T) ^ k / (k.factorial : ℝ) := fun N => by
        rw [← hsum.sum_add_tsum_nat_add N, add_sub_cancel_left]
        congr 1; ext k; rw [add_comm N k]
      simp_rw [htsum]
      have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, C * (L * T) ^ k / (k.factorial : ℝ))).sub
        hsum.hasSum.tendsto_sum_nat
      simpa only [sub_self] using hsub
    obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp htail) ε hε
    refine ⟨M₀, fun m hm n hn t ht => ?_⟩
    have hstep : ∀ {a b : ℕ}, M₀ ≤ a → a ≤ b → |pic b t - pic a t| < ε := fun {a b} ha hab => by
      have htel : pic b t - pic a t = ∑ k ∈ Finset.range (b - a), (pic (a + k + 1) t - pic (a + k) t) := by
        have h1 := Finset.sum_range_sub (fun k => pic (a + k) t) (b - a)
        simp only [add_zero, Nat.add_sub_cancel' hab] at h1
        rw [← h1]; refine Finset.sum_congr rfl fun k _ => by rw [add_assoc]
      rw [htel]
      have htri : |∑ k ∈ Finset.range (b - a), (pic (a + k + 1) t - pic (a + k) t)| ≤
          ∑ k ∈ Finset.range (b - a), C * (L * T) ^ (a + k) / ((a + k).factorial : ℝ) := by
        calc |∑ k ∈ Finset.range (b - a), (pic (a + k + 1) t - pic (a + k) t)|
            ≤ ∑ k ∈ Finset.range (b - a), |pic (a + k + 1) t - pic (a + k) t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (b - a), C * (L * t) ^ (a + k) / ((a + k).factorial : ℝ) :=
              Finset.sum_le_sum fun k _ => hC (a + k) t ht
          _ ≤ ∑ k ∈ Finset.range (b - a), C * (L * T) ^ (a + k) / ((a + k).factorial : ℝ) :=
              Finset.sum_le_sum fun k _ => by
                refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (mul_nonneg hL_nn ht.1) (mul_le_mul_of_nonneg_left ht.2 hL_nn) _) hC_nn)
                  (Nat.cast_nonneg _)
      have hsum_a : Summable (fun k : ℕ => C * (L * T) ^ (a + k) / ((a + k).factorial : ℝ)) :=
        hsum.comp_injective (add_right_injective a)
      have hle_tsum : ∑ k ∈ Finset.range (b - a), C * (L * T) ^ (a + k) / ((a + k).factorial : ℝ) ≤
          ∑' k : ℕ, C * (L * T) ^ (a + k) / ((a + k).factorial : ℝ) :=
        hsum_a.sum_le_tsum _ fun k _ => by positivity
      have hlt_eps : ∑' k : ℕ, C * (L * T) ^ (a + k) / ((a + k).factorial : ℝ) < ε := by
        have h1 := hM₀ a ha
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun k => by positivity)] at h1
        exact h1
      exact (htri.trans hle_tsum).trans_lt hlt_eps
    rcases le_total m n with hmn | hnm
    · rw [abs_sub_comm]; exact hstep hm hmn
    · exact hstep hn hnm
  -- Define global limit `u` on `ℝ` via `max t 0`
  let u_raw : ℝ → ℝ := fun t => limUnder atTop (fun n => pic n t)
  have htend_pt : ∀ t, 0 ≤ t → Tendsto (fun n => pic n t) atTop (𝓝 (u_raw t)) := fun t ht => by
    have hc : CauchySeq (fun n => pic n t) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_unif t ht ε hε
      exact ⟨N, fun m hm n hn => by rw [Real.dist_eq]; exact hN m hm n hn t ⟨ht, le_rfl⟩⟩
    exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)
  have htend_unif : ∀ T : ℝ, 0 ≤ T → ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ t ∈ Icc 0 T,
      |pic n t - u_raw t| ≤ ε := fun T hT ε hε => by
    obtain ⟨N, hN⟩ := hcauchy_unif T hT ε hε
    refine ⟨N, fun n hn t ht => ?_⟩
    have hlim : Tendsto (fun m => |pic n t - pic m t|) atTop (𝓝 |pic n t - u_raw t|) :=
      ((tendsto_const_nhds.sub (htend_pt t ht.1)).abs)
    exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨N, fun m hm => (hN n hn m hm t ht).le⟩)
  let u : ℝ → ℝ := fun t => u_raw (max t 0)
  have hu_eq : ∀ t, 0 ≤ t → u t = u_raw t := fun t ht => by simp [u, max_eq_left ht]
  have hu_cont_on : ContinuousOn u_raw (Ici 0) := by
    rw [Metric.continuousOn_iff]; intro t₀ ht₀ ε hε
    obtain ⟨N, hN⟩ := htend_unif (t₀ + 1) (by linarith [mem_Ici.mp ht₀]) (ε / 3) (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp (hpic_cont N) t₀ (ε / 3) (by positivity)
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun t ht hlt => ?_⟩
    have ht_le : t ≤ t₀ + 1 := by
      have h1 : |t - t₀| < 1 := by simpa [Real.dist_eq] using hlt.trans_le (min_le_right _ _)
      linarith [(abs_lt.mp h1).2]
    have h1 : |pic N t - u_raw t| ≤ ε / 3 := hN N le_rfl t ⟨ht, ht_le⟩
    have h2 : |pic N t₀ - u_raw t₀| ≤ ε / 3 := hN N le_rfl t₀ ⟨ht₀, by linarith⟩
    have h3 : |pic N t - pic N t₀| < ε / 3 := by
      simpa [Real.dist_eq] using hδ t (hlt.trans_le (min_le_left _ _))
    rw [Real.dist_eq]
    calc |u_raw t - u_raw t₀| = |(u_raw t - pic N t) + (pic N t - pic N t₀) + (pic N t₀ - u_raw t₀)| := by ring_nf
      _ ≤ |u_raw t - pic N t| + |pic N t - pic N t₀| + |pic N t₀ - u_raw t₀| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |pic N t - u_raw t| + |pic N t - pic N t₀| + |pic N t₀ - u_raw t₀| := by rw [abs_sub_comm (u_raw t)]
      _ < ε := by linarith
  have hu_cont : Continuous u :=
    hu_cont_on.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hu_zero : u 0 = y₀ := by
    rw [hu_eq 0 le_rfl]
    have h1 := htend_pt 0 le_rfl
    have h2 : Tendsto (fun n => pic n 0) atTop (𝓝 y₀) := by simp [hpic_zero]
    exact tendsto_nhds_unique h1 h2
  -- Integral equation `u t = y₀ + ∫_0^t H(lam * (u s - g s)) ds` for `t ≥ 0`
  have hu_int_eq : ∀ t, 0 ≤ t → u t = y₀ + ∫ s in (0 : ℝ)..t, ham M (lam * (u s - g s)) := fun t ht => by
    have hlim_lhs : Tendsto (fun n => pic (n + 1) t) atTop (𝓝 (u t)) := by
      rw [hu_eq t ht]; exact (htend_pt t ht).comp (tendsto_add_atTop_nat 1)
    have hbody_u : Continuous (fun s => ham M (lam * (u s - g s))) :=
      (continuous_ham M).comp (continuous_const.mul (hu_cont.sub hg))
    have hlim_int : Tendsto (fun n => ∫ s in (0 : ℝ)..t, ham M (lam * (pic n s - g s)))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, ham M (lam * (u s - g s)))) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      set D : ℝ := L * t + 1
      have hD_pos : 0 < D := by dsimp only [D]; positivity
      obtain ⟨N, hN⟩ := htend_unif t ht (ε / (2 * D)) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hbody_n : Continuous (fun s => ham M (lam * (pic n s - g s))) :=
        (continuous_ham M).comp (continuous_const.mul ((hpic_cont n).sub hg))
      rw [← intervalIntegral.integral_sub (hbody_n.intervalIntegrable _ _) (hbody_u.intervalIntegrable _ _)]
      have h1 : |∫ s in (0 : ℝ)..t, (ham M (lam * (pic n s - g s)) - ham M (lam * (u s - g s)))| ≤
          ∫ s in (0 : ℝ)..t, (L * (ε / (2 * D))) := by
        have ha : |∫ s in (0 : ℝ)..t, (ham M (lam * (pic n s - g s)) - ham M (lam * (u s - g s)))| ≤
            ∫ s in (0 : ℝ)..t, |ham M (lam * (pic n s - g s)) - ham M (lam * (u s - g s))| := by
          have h1' := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
            (f := fun s => ham M (lam * (pic n s - g s)) - ham M (lam * (u s - g s))) ht
          simpa [Real.norm_eq_abs] using h1'
        refine ha.trans (intervalIntegral.integral_mono_on ht
          ((hbody_n.sub hbody_u).abs.intervalIntegrable _ _) intervalIntegrable_const fun s hs => ?_)
        have hsub : (pic n s - g s) - (u s - g s) = pic n s - u_raw s := by rw [hu_eq s hs.1]; ring
        have hlip := hH_lip (pic n s - g s) (u s - g s)
        rw [hsub] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (hN n hn s hs) hL_nn)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
      have h2 : t * (L * (ε / (2 * D))) < ε := by
        have hmul : (L * t) * (ε / (2 * D)) ≤ D * (ε / (2 * D)) :=
          mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (by positivity)
        have hdiv : D * (ε / (2 * D)) = ε / 2 := by field_simp [hD_pos.ne']
        linarith
      exact h1.trans_lt h2
    exact tendsto_nhds_unique hlim_lhs (tendsto_const_nhds.add hlim_int)
  refine ⟨u, hu_cont, hu_zero, fun t ht => ?_⟩
  have hbody_u : Continuous (fun s => ham M (lam * (u s - g s))) :=
    (continuous_ham M).comp (continuous_const.mul (hu_cont.sub hg))
  have hderiv : HasDerivAt (fun τ => y₀ + ∫ s in (0 : ℝ)..τ, ham M (lam * (u s - g s)))
      (ham M (lam * (u t - g t))) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right (hbody_u.intervalIntegrable 0 t)
      (hbody_u.stronglyMeasurableAtFilter volume (𝓝 t)) hbody_u.continuousAt
    simpa using h1.const_add y₀
  exact hderiv.hasDerivWithinAt.congr (fun τ hτ => hu_int_eq τ hτ) (hu_int_eq t ht)

/-! ### 3. Uniqueness via Exponential Gronwall -/

private lemma eq_on_Ici_of_ode {M : Model} {lam : ℝ} (hlam : 0 ≤ lam)
    {u v g : ℝ → ℝ} (hu0 : u 0 = v 0)
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (ham M (lam * (u t - g t))) (Ici 0) t)
    (hv : ∀ t, 0 ≤ t → HasDerivWithinAt v (ham M (lam * (v t - g t))) (Ici 0) t) :
    ∀ t, 0 ≤ t → u t = v t := by
  set L : ℝ := lam * M.f M.sbar
  have hL_nn : 0 ≤ L := mul_nonneg hlam (f_nonneg_le ⟨M.sbar_pos.le, le_rfl⟩).1
  let φ : ℝ → ℝ := fun t => (u t - v t) ^ 2 * Real.exp (-2 * L * t)
  have hφ_deriv : ∀ t, 0 ≤ t →
      HasDerivWithinAt φ ((2 * (u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))) -
        2 * L * (u t - v t) ^ 2) * Real.exp (-2 * L * t)) (Ici 0) t := fun t ht => by
    have hsub : HasDerivWithinAt (fun τ => u τ - v τ)
        (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))) (Ici 0) t := (hu t ht).sub (hv t ht)
    have hsq : HasDerivWithinAt (fun τ => (u τ - v τ) ^ 2)
        (2 * (u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t)))) (Ici 0) t := by
      have h1 : HasDerivWithinAt (fun τ => (u τ - v τ) * (u τ - v τ))
          ((ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))) * (u t - v t) +
           (u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t)))) (Ici 0) t :=
        hsub.mul hsub
      have heq : (fun τ => (u τ - v τ) * (u τ - v τ)) = fun τ => (u τ - v τ) ^ 2 := by
        ext τ; ring
      rw [heq] at h1
      exact h1.congr_deriv (by ring)
    have hexp : HasDerivWithinAt (fun τ => Real.exp (-2 * L * τ))
        ((-2 * L) * Real.exp (-2 * L * t)) (Ici 0) t := by
      have hlin : HasDerivAt (fun τ : ℝ => -2 * L * τ) (-2 * L) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * L)
      simpa [mul_comm] using (hlin.exp).hasDerivWithinAt
    have hmul : HasDerivWithinAt φ
        (2 * (u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))) * Real.exp (-2 * L * t) +
         (u t - v t) ^ 2 * ((-2 * L) * Real.exp (-2 * L * t))) (Ici 0) t :=
      hsq.mul hexp
    exact hmul.congr_deriv (by ring)
  have hφ_nonpos : ∀ t ∈ interior (Ici (0 : ℝ)),
      (2 * (u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))) -
        2 * L * (u t - v t) ^ 2) * Real.exp (-2 * L * t) ≤ 0 := fun t _ => by
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hlip : |ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))| ≤ L * |u t - v t| := by
      have h1 := ham_abs_sub_le M (lam * (u t - g t)) (lam * (v t - g t))
      have hsub : lam * (u t - g t) - lam * (v t - g t) = lam * (u t - v t) := by ring
      rw [hsub, abs_mul, abs_of_nonneg hlam] at h1
      calc |ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))| ≤ M.f M.sbar * (lam * |u t - v t|) := h1
        _ = L * |u t - v t| := by dsimp only [L]; ring
    have hprod : (u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))) ≤ L * (u t - v t) ^ 2 := by
      calc (u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t)))
          ≤ |(u t - v t) * (ham M (lam * (u t - g t)) - ham M (lam * (v t - g t)))| := le_abs_self _
        _ = |u t - v t| * |ham M (lam * (u t - g t)) - ham M (lam * (v t - g t))| := abs_mul _ _
        _ ≤ |u t - v t| * (L * |u t - v t|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
        _ = L * (|u t - v t| ^ 2) := by ring
        _ = L * (u t - v t) ^ 2 := by rw [sq_abs]
    linarith
  have hφ_cont : ContinuousOn φ (Ici 0) := fun t ht => (hφ_deriv t ht).continuousWithinAt
  have hφ_anti : AntitoneOn φ (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hφ_cont
      (fun t ht => (hφ_deriv t (interior_subset ht)).mono interior_subset) hφ_nonpos
  intro t ht
  have hle0 : φ t ≤ φ 0 := hφ_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hφ0 : φ 0 = 0 := by simp [φ, hu0]
  rw [hφ0] at hle0
  have hsq0 : (u t - v t) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hle0 (Real.exp_pos _)
  have hsq_eq : (u t - v t) ^ 2 = 0 := le_antisymm hsq0 (sq_nonneg _)
  linarith [sq_eq_zero_iff.mp hsq_eq]

end CondBasedProdHJB

open CondBasedProd

theorem solution (M : Model) (lam : ℝ) (hlam : 0 ≤ lam) :
    (∃ J, IsHJBSolution M lam J) ∧
      ∀ J J', IsHJBSolution M lam J → IsHJBSolution M lam J' →
        ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → J x t = J' x t := by
  constructor
  · -- Existence by recursion on `d = M.ξ - x`
    let step : (d : ℕ) → {u : ℝ → ℝ // Continuous u ∧
        (d ≤ M.ξ → u 0 = -M.cm (M.ξ - d))} := Nat.rec
      ⟨fun t => M.r 0 * t - M.cm M.ξ,
        (continuous_const.mul continuous_id).sub continuous_const,
        fun _ => by simp⟩
      fun d prev =>
        let hex := CondBasedProdHJB.exists_ode_solution M hlam (-M.cm (M.ξ - (d + 1))) prev.2.1
        ⟨hex.choose, hex.choose_spec.1, fun _ => hex.choose_spec.2.1⟩
    have hstep_deriv : ∀ d : ℕ, ∀ t, 0 ≤ t →
        HasDerivWithinAt (step (d + 1)).1
          (CondBasedProdHJB.ham M (lam * ((step (d + 1)).1 t - (step d).1 t))) (Ici 0) t := fun d t ht =>
      (CondBasedProdHJB.exists_ode_solution M hlam (-M.cm (M.ξ - (d + 1))) (step d).2.1).choose_spec.2.2 t ht
    let J : ℕ → ℝ → ℝ := fun x t => (step (M.ξ - x)).1 t
    refine ⟨J, ?_, ?_, ?_⟩
    · intro x hx
      have h1 : M.ξ - (M.ξ - x) = x := Nat.sub_sub_self hx
      simpa [J, h1] using (step (M.ξ - x)).2.2 (Nat.sub_le M.ξ x)
    · intro x hx t ht
      refine ⟨CondBasedProdHJB.ham M (lam * (J x t - J (x + 1) t)),
        CondBasedProdHJB.isGreatest_ham M lam (J x t - J (x + 1) t), ?_⟩
      have hsub : M.ξ - x = (M.ξ - (x + 1)) + 1 := by omega
      have hJ_eq : J x = (step ((M.ξ - (x + 1)) + 1)).1 := by dsimp only [J]; rw [hsub]
      rw [hJ_eq]
      exact hstep_deriv (M.ξ - (x + 1)) t ht
    · intro t _
      have hJξ : J M.ξ = fun τ => M.r 0 * τ - M.cm M.ξ := by dsimp only [J]; rw [Nat.sub_self]; rfl
      rw [hJξ]
      have h1 : HasDerivAt (fun τ : ℝ => M.r 0 * τ - M.cm M.ξ) (M.r 0) t := by
        simpa using ((hasDerivAt_id t).const_mul (M.r 0)).sub_const (M.cm M.ξ)
      exact h1.hasDerivWithinAt
  · -- Uniqueness by induction on `d = M.ξ - x`
    intro J J' hJ hJ' x hx
    suffices h : ∀ d : ℕ, d ≤ M.ξ → ∀ t, 0 ≤ t → J (M.ξ - d) t = J' (M.ξ - d) t by
      have h1 := h (M.ξ - x) (Nat.sub_le M.ξ x)
      rwa [Nat.sub_sub_self hx] at h1
    intro d
    induction d with
    | zero =>
      intro _ t ht
      have hdiff_deriv : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun s => J M.ξ s - J' M.ξ s) 0 (Ici 0) τ := fun τ hτ => by
        have h1 := (hJ.2.2 τ hτ).sub (hJ'.2.2 τ hτ)
        rw [sub_self] at h1; exact h1
      have hcont : ContinuousOn (fun s => J M.ξ s - J' M.ξ s) (Ici 0) :=
        fun τ hτ => (hdiff_deriv τ hτ).continuousWithinAt
      have hle : J M.ξ t - J' M.ξ t ≤ J M.ξ 0 - J' M.ξ 0 :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hcont
          (fun τ hτ => (hdiff_deriv τ (interior_subset hτ)).mono interior_subset) (fun _ _ => le_rfl)
          (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have hge : J M.ξ 0 - J' M.ξ 0 ≤ J M.ξ t - J' M.ξ t :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
          (fun τ hτ => (hdiff_deriv τ (interior_subset hτ)).mono interior_subset) (fun _ _ => le_rfl)
          (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
      have h0 : J M.ξ 0 - J' M.ξ 0 = 0 := by rw [hJ.1 M.ξ le_rfl, hJ'.1 M.ξ le_rfl, sub_self]
      rw [Nat.sub_zero]; linarith
    | succ d ih =>
      intro hd t ht
      have hx_lt : M.ξ - (d + 1) < M.ξ := by omega
      have hx_succ : M.ξ - (d + 1) + 1 = M.ξ - d := by omega
      have hIH : ∀ τ, 0 ≤ τ → J (M.ξ - d) τ = J' (M.ξ - d) τ := ih (by omega)
      have hu : ∀ τ, 0 ≤ τ → HasDerivWithinAt (J (M.ξ - (d + 1)))
          (CondBasedProdHJB.ham M (lam * (J (M.ξ - (d + 1)) τ - J (M.ξ - d) τ))) (Ici 0) τ := fun τ hτ => by
        obtain ⟨v, hv_gr, hv_der⟩ := hJ.2.1 (M.ξ - (d + 1)) hx_lt τ hτ
        have hv_eq : v = CondBasedProdHJB.ham M (lam * (J (M.ξ - (d + 1)) τ - J (M.ξ - d) τ)) := by
          rw [← hx_succ]
          exact hv_gr.unique (CondBasedProdHJB.isGreatest_ham M lam _)
        rwa [← hv_eq]
      have hv : ∀ τ, 0 ≤ τ → HasDerivWithinAt (J' (M.ξ - (d + 1)))
          (CondBasedProdHJB.ham M (lam * (J' (M.ξ - (d + 1)) τ - J (M.ξ - d) τ))) (Ici 0) τ := fun τ hτ => by
        obtain ⟨v, hv_gr, hv_der⟩ := hJ'.2.1 (M.ξ - (d + 1)) hx_lt τ hτ
        have hv_eq : v = CondBasedProdHJB.ham M (lam * (J' (M.ξ - (d + 1)) τ - J (M.ξ - d) τ)) := by
          rw [hIH τ hτ, ← hx_succ]
          exact hv_gr.unique (CondBasedProdHJB.isGreatest_ham M lam _)
        rwa [← hv_eq]
      exact CondBasedProdHJB.eq_on_Ici_of_ode hlam
        (by rw [hJ.1 _ hx_lt.le, hJ'.1 _ hx_lt.le]) hu hv t ht
