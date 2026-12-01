-- Prove2me | solution 1 for TeschlODE.Frobenius.analytic_existence_uniqueness
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T04:04:16.352834+00:00
-- url     : https://prove2.me/submissions/462c5571-3b6c-4beb-99ca-1c3bb669b512

import Mathlib

open Set Metric Filter MeasureTheory
open scoped Topology BigOperators

private theorem radial_estimate {c z : ℂ} {R C : ℝ} {g h : ℂ → ℂ} (n : ℕ)
    (hz : z ∈ closedBall c R) (hg : ∀ x ∈ closedBall c R, HasDerivAt g (h x) x)
    (hb : ∀ x ∈ closedBall c R, ‖h x‖ ≤ C * ‖x - c‖ ^ n) :
    ‖g z - g c‖ ≤ C * ‖z - c‖ ^ (n + 1) / (n + 1) := by
  let path : ℂ → ℂ := fun t => c + t * (z - c)
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖path t - c‖ = t * ‖z - c‖ := by
    simp [path, Complex.norm_real, abs_of_nonneg ht]
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ closedBall c R := by
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    rw [hnorm t ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hz
  have hpath (t : ℂ) : HasDerivAt path (z - c) t := by
    simpa [path] using ((hasDerivAt_id t).mul_const (z - c)).const_add c
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => g (path u)) (h (path t) * (z - c)) t :=
    ((hg _ (hm t ht)).comp _ (hpath _)).comp_ofReal
  let B : ℝ → ℝ := fun t => (C * ‖z - c‖ ^ (n + 1)) * t ^ n
  have hB : Continuous B := continuous_const.mul (continuous_id.pow n)
  have hle : ‖g (path (1 : ℝ)) - g (path (0 : ℝ))‖ ≤ ∫ t in (0 : ℝ)..1, B t := by
    apply norm_sub_le_integral_of_norm_deriv_le_of_le
      (f := fun t : ℝ => g (path t)) (B := B) zero_le_one
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · refine Eventually.of_forall fun t ht => ?_
      have ht' := Ioo_subset_Icc_self ht
      rw [(hd t ht').deriv, norm_mul]
      calc
        _ ≤ (C * ‖path t - c‖ ^ n) * ‖z - c‖ :=
          mul_le_mul_of_nonneg_right (hb _ (hm t ht')) (norm_nonneg _)
        _ = B t := by rw [hnorm t ht'.1, mul_pow]; dsimp [B]; ring
    · exact hB.intervalIntegrable _ _
  rw [show path (1 : ℝ) = z by simp [path], show path (0 : ℝ) = c by simp [path]] at hle
  convert hle using 1
  simp [B, intervalIntegral.integral_const_mul, integral_pow, div_eq_mul_inv]

private theorem picard_lipschitz {f : ℂ × ℂ → ℂ} {z₀ w₀ : ℂ} {ε δ M r : ℝ}
    (hf : DifferentiableOn ℂ f (ball z₀ ε ×ˢ ball w₀ δ))
    (hb : ∀ z ∈ ball z₀ ε ×ˢ ball w₀ δ, ‖f z‖ ≤ M)
    (hM : 0 ≤ M) (hre : r < ε) (hrδ : M * r < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ closedBall z₀ r, ∀ u ∈ closedBall w₀ (M * r),
      ∀ v ∈ closedBall w₀ (M * r), ‖f (z, u) - f (z, v)‖ ≤ K * ‖u - v‖ := by
  let η := (δ - M * r) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  refine ⟨M / η, div_nonneg hM hη.le, ?_⟩
  intro z hz u hu v hv
  have hze : z ∈ ball z₀ ε := closedBall_subset_ball hre hz
  let fz (w : ℂ) := f (z, w)
  have hfz : DifferentiableOn ℂ fz (ball w₀ δ) := by
    intro w hw
    exact ((hf.differentiableAt ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨hze, hw⟩)).comp w
      ((differentiableAt_const z).prodMk differentiableAt_id)).differentiableWithinAt
  have hsmall (x : ℂ) (hx : x ∈ closedBall w₀ (M * r)) : closedBall x η ⊆ ball w₀ δ := by
    intro y hy
    rw [mem_ball]
    exact (dist_triangle y x w₀).trans_lt (by
      have hhx := mem_closedBall.mp hx
      have hhy := mem_closedBall.mp hy
      dsimp [η] at hhy ⊢
      linarith)
  have hder (x : ℂ) (hx : x ∈ closedBall w₀ (M * r)) : ‖deriv fz x‖ ≤ M / η :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hη
      (hfz.mono (closure_ball_subset_closedBall.trans (hsmall x hx))).diffContOnCl
      (fun y hy => hb (z, y) ⟨hze, hsmall x hx (sphere_subset_closedBall hy)⟩)
  exact (convex_closedBall w₀ (M * r)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hfz.differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hrδ hx)))
    hder hv hu

private theorem iterate_majorant (M K t : ℝ) (n : ℕ) :
    (K * (M * K ^ n / (Nat.factorial (n + 1) : ℝ))) * t ^ (n + 1 + 1) / ((n + 1 : ℕ) + 1 : ℝ) =
      (M * K ^ (n + 1) / (Nat.factorial (n + 1 + 1) : ℝ)) * t ^ (n + 1 + 1) := by
  rw [Nat.factorial_succ (n + 1), Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ K]
  have hn : (Nat.factorial (n + 1) : ℝ) ≠ 0 := by positivity
  have hn' : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

theorem solution (f : ℂ × ℂ → ℂ) (z₀ w₀ : ℂ) (ε δ M ε₀ : ℝ)
    (Ω : Set (ℂ × ℂ)) (hε : 0 < ε) (hδ : 0 < δ)
    (hΩ : Ω = {x : ℂ × ℂ | ‖x.1 - z₀‖ < ε ∧ ‖x.2 - w₀‖ < δ})
    (hf : DifferentiableOn ℂ f Ω)
    (hbdd : BddAbove ((fun x => ‖f x‖) '' Ω))
    (hM : M = sSup ((fun x => ‖f x‖) '' Ω))
    (hε₀ : ε₀ = if M = 0 then ε else min ε (δ / M)) :
    ∃ w : ℂ → ℂ, w z₀ = w₀ ∧
      (∀ z ∈ Metric.ball z₀ ε₀, (z, w z) ∈ Ω ∧ HasDerivAt w (f (z, w z)) z) ∧
      ∀ v : ℂ → ℂ, v z₀ = w₀ →
        (∀ z ∈ Metric.ball z₀ ε₀, (z, v z) ∈ Ω ∧ HasDerivAt v (f (z, v z)) z) →
        ∀ z ∈ Metric.ball z₀ ε₀, v z = w z := by
  classical
  have hΩ' : Ω = ball z₀ ε ×ˢ ball w₀ δ := by
    ext x
    simp [hΩ, Metric.mem_ball, dist_eq_norm]
  have hO : IsOpen Ω := hΩ' ▸ isOpen_ball.prod isOpen_ball
  have hbound (x : ℂ × ℂ) (hx : x ∈ Ω) : ‖f x‖ ≤ M := by
    rw [hM]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  have hzΩ : (z₀, w₀) ∈ Ω := by rw [hΩ']; exact ⟨mem_ball_self hε, mem_ball_self hδ⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hbound _ hzΩ)
  have hεr : 0 < ε₀ ∧ ε₀ ≤ ε := by
    by_cases h : M = 0
    · simpa [hε₀, h] using hε
    · rw [hε₀, if_neg h, lt_min_iff]
      exact ⟨⟨hε, div_pos hδ (lt_of_le_of_ne hM0 (Ne.symm h))⟩, min_le_left _ _⟩
  have hrM (r : ℝ) (hr : r < ε₀) : M * r < δ := by
    by_cases h : M = 0
    · simp [h, hδ]
    · have hm : 0 < M := lt_of_le_of_ne hM0 (Ne.symm h)
      have hh : r < δ / M := hr.trans_le (by simp [hε₀, h])
      rw [mul_comm]
      exact (lt_div_iff₀ hm).mp hh
  have hdisc {z : ℂ} (hz : z ∈ ball z₀ ε₀) : ‖z - z₀‖ < ε₀ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hz
  have graph_mem {u : ℂ → ℂ} (hu : ∀ z ∈ ball z₀ ε₀, ‖u z - w₀‖ ≤ M * ‖z - z₀‖)
      (z : ℂ) (hz : z ∈ ball z₀ ε₀) : (z, u z) ∈ Ω := by
    rw [hΩ]
    exact ⟨(hdisc hz).trans_le hεr.2, (hu z hz).trans_lt (hrM _ (hdisc hz))⟩
  have slope_bound {u d : ℂ → ℂ} (hu : u z₀ = w₀)
      (hd : ∀ z ∈ ball z₀ ε₀, HasDerivAt u (d z) z)
      (hb : ∀ z ∈ ball z₀ ε₀, ‖d z‖ ≤ M) :
      ∀ z ∈ ball z₀ ε₀, ‖u z - w₀‖ ≤ M * ‖z - z₀‖ := by
    intro z hz
    have hc : closedBall z₀ ‖z - z₀‖ ⊆ ball z₀ ε₀ := closedBall_subset_ball (hdisc hz)
    simpa [hu] using radial_estimate 0 (show z ∈ closedBall z₀ ‖z - z₀‖ by simp [dist_eq_norm])
      (fun x hx => hd x (hc hx)) (C := M) (fun x hx => by simpa using hb x (hc hx))
  let S := {u : ℂ → ℂ // u z₀ = w₀ ∧ DifferentiableOn ℂ u (ball z₀ ε₀) ∧
    ∀ z ∈ ball z₀ ε₀, ‖u z - w₀‖ ≤ M * ‖z - z₀‖}
  have step_ex (u : S) : ∃ v : S, ∀ z ∈ ball z₀ ε₀, HasDerivAt v.1 (f (z, u.1 z)) z := by
    have ha : DifferentiableOn ℂ (fun z => f (z, u.1 z)) (ball z₀ ε₀) :=
      hf.comp (differentiableOn_id.prodMk u.2.2.1) (graph_mem u.2.2.2)
    obtain ⟨v, hv, hd⟩ := ha.isExactOn_ball.with_val_at z₀ w₀
    exact ⟨⟨v, hv, fun z hz => (hd z hz).differentiableAt.differentiableWithinAt,
      slope_bound hv hd fun z hz => hbound _ (graph_mem u.2.2.2 _ hz)⟩, hd⟩
  choose step hdstep using step_ex
  let start : S := ⟨fun _ => w₀, rfl, differentiableOn_const w₀,
    fun z _ => by simpa using mul_nonneg hM0 (norm_nonneg (z - z₀))⟩
  let U : ℕ → S := Nat.rec start fun _ x => step x
  let u (n : ℕ) : ℂ → ℂ := (U n).1
  have hu0 (z : ℂ) : u 0 z = w₀ := rfl
  have huc (n : ℕ) : u n z₀ = w₀ := (U n).2.1
  have hdiff (n : ℕ) : DifferentiableOn ℂ (u n) (ball z₀ ε₀) := (U n).2.2.1
  have hub (n : ℕ) : ∀ z ∈ ball z₀ ε₀, ‖u n z - w₀‖ ≤ M * ‖z - z₀‖ := (U n).2.2.2
  have hdu (n : ℕ) (z : ℂ) (hz : z ∈ ball z₀ ε₀) :
      HasDerivAt (u (n + 1)) (f (z, u n z)) z := hdstep (U n) z hz
  have hlip (r : ℝ) (hr : r < ε₀) : ∃ K : ℝ, 0 ≤ K ∧
      ∀ z ∈ closedBall z₀ r, ∀ a ∈ closedBall w₀ (M * r),
        ∀ b ∈ closedBall w₀ (M * r), ‖f (z, a) - f (z, b)‖ ≤ K * ‖a - b‖ := by
    exact picard_lipschitz (hΩ' ▸ hf) (hΩ' ▸ hbound) hM0 (hr.trans_le hεr.2) (hrM r hr)
  have graph_closed {r : ℝ} (hr : r < ε₀) {g : ℂ → ℂ}
      (hg : ∀ z ∈ ball z₀ ε₀, ‖g z - w₀‖ ≤ M * ‖z - z₀‖)
      (z : ℂ) (hz : z ∈ closedBall z₀ r) : g z ∈ closedBall w₀ (M * r) := by
    rw [mem_closedBall, dist_eq_norm]
    exact (hg z (closedBall_subset_ball hr hz)).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hz) hM0)
  let d (n : ℕ) (z : ℂ) := u (n + 1) z - u n z
  let W (z : ℂ) := w₀ + ∑' n, d n z
  have diffBound {r K : ℝ} (hr : r < ε₀) (hK : 0 ≤ K)
      (hLip : ∀ z ∈ closedBall z₀ r, ∀ a ∈ closedBall w₀ (M * r),
        ∀ b ∈ closedBall w₀ (M * r), ‖f (z, a) - f (z, b)‖ ≤ K * ‖a - b‖) :
      ∀ n z, z ∈ closedBall z₀ r →
        ‖d n z‖ ≤ (M * K ^ n / (Nat.factorial (n + 1) : ℝ)) * ‖z - z₀‖ ^ (n + 1) := by
    have hsub := closedBall_subset_ball (x := z₀) hr
    intro n
    induction n with
    | zero => intro z hz; simpa [d, hu0] using hub 1 z (hsub hz)
    | succ n ih =>
      intro z hz
      have hd (x : ℂ) (hx : x ∈ closedBall z₀ r) :
          HasDerivAt (d (n + 1)) (f (x, u (n + 1) x) - f (x, u n x)) x :=
        (hdu (n + 1) x (hsub hx)).sub (hdu n x (hsub hx))
      have hb (x : ℂ) (hx : x ∈ closedBall z₀ r) :
          ‖f (x, u (n + 1) x) - f (x, u n x)‖ ≤
            (K * (M * K ^ n / (Nat.factorial (n + 1) : ℝ))) * ‖x - z₀‖ ^ (n + 1) := by
        calc
          _ ≤ K * ‖d n x‖ :=
            hLip x hx _ (graph_closed hr (hub (n + 1)) x hx) _ (graph_closed hr (hub n) x hx)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih x hx) hK
      have h := radial_estimate (n + 1) hz hd hb
      rw [iterate_majorant] at h
      simpa [d, huc] using h
  have hlocal : TendstoLocallyUniformlyOn u W atTop (ball z₀ ε₀) := by
    refine Metric.tendstoLocallyUniformlyOn_iff.2 fun e he z hz => ?_
    obtain ⟨r, hzr, hr⟩ := exists_between (hdisc hz)
    have hr0 : 0 ≤ r := (norm_nonneg _).trans hzr.le
    obtain ⟨K, hK, hLip⟩ := hlip r hr
    have hsum : Summable (fun n : ℕ => (M * r) * ((K * r) ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial _).mul_left _
    have hb (n : ℕ) (x : ℂ) (hx : x ∈ closedBall z₀ r) :
        ‖d n x‖ ≤ (M * r) * ((K * r) ^ n / (n.factorial : ℝ)) := by
      have hd := diffBound hr hK hLip n x hx
      have hrx : ‖x - z₀‖ ≤ r := by simpa [dist_eq_norm] using hx
      calc
        _ ≤ (M * K ^ n / (Nat.factorial (n + 1) : ℝ)) * r ^ (n + 1) :=
          hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hrx _) (by positivity))
        _ ≤ (M * K ^ n / (n.factorial : ℝ)) * r ^ (n + 1) := by
          gcongr
          omega
        _ = _ := by rw [mul_pow, pow_succ r]; ring
    have ht := tendstoUniformlyOn_tsum_nat hsum hb
    have hsum_eq (n : ℕ) (x : ℂ) : (∑ i ∈ Finset.range n, d i x) = u n x - w₀ := by
      simpa only [d, hu0] using Finset.sum_range_sub (fun i => u i x) n
    have ht' : TendstoUniformlyOn u W atTop (closedBall z₀ r) := by
      rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
      intro e he
      filter_upwards [ht e he] with n hn x hx
      have hh := hn x hx
      rw [hsum_eq, dist_eq_norm] at hh
      rw [dist_eq_norm]
      convert hh using 2
      simp only [W]
      abel
    refine ⟨closedBall z₀ r, ?_, Metric.tendstoUniformlyOn_iff.1 ht' e he⟩
    apply mem_nhdsWithin_of_mem_nhds
    exact mem_of_superset (isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_eq_norm] using hzr))
      ball_subset_closedBall
  have hWe : W z₀ = w₀ := by simp [W, d, huc]
  have hWdif := hlocal.differentiableOn (Eventually.of_forall hdiff) isOpen_ball
  have hWbound : ∀ z ∈ ball z₀ ε₀, ‖W z - w₀‖ ≤ M * ‖z - z₀‖ := by
    intro z hz
    exact le_of_tendsto (((hlocal.tendsto_at hz).sub_const w₀).norm) (Eventually.of_forall fun n => hub n z hz)
  have hWD (z : ℂ) (hz : z ∈ ball z₀ ε₀) : HasDerivAt W (f (z, W z)) z := by
    have hd := (hlocal.deriv (Eventually.of_forall hdiff) isOpen_ball).tendsto_at hz
    have hd' := hd.comp (tendsto_add_atTop_nat 1)
    have hp := tendsto_const_nhds.prodMk_nhds (hlocal.tendsto_at hz) (x := z)
    have hfz := (hf.continuousOn.continuousAt (hO.mem_nhds (graph_mem hWbound z hz))).tendsto.comp hp
    have hh : deriv W z = f (z, W z) := tendsto_nhds_unique
      (hd'.congr fun n => (hdu n z hz).deriv) hfz
    simpa [hh] using (hWdif.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  refine ⟨W, hWe, fun z hz => ⟨graph_mem hWbound z hz, hWD z hz⟩, ?_⟩
  intro v hv hvs z hz
  have hvb := slope_bound hv (fun x hx => (hvs x hx).2) (fun x hx => hbound _ (hvs x hx).1)
  obtain ⟨r, hzr, hr⟩ := exists_between (hdisc hz)
  obtain ⟨K, hK, hL⟩ := hlip r hr
  have hsub := closedBall_subset_ball (x := z₀) hr
  have hdz : z ∈ closedBall z₀ r := by simpa [dist_eq_norm] using hzr.le
  let g (x : ℂ) := v x - W x
  have hg0 : g z₀ = 0 := by simp [g, hv, hWe]
  have hgd (x : ℂ) (hx : x ∈ closedBall z₀ r) : HasDerivAt g (f (x, v x) - f (x, W x)) x :=
    (hvs x (hsub hx)).2.sub (hWD x (hsub hx))
  have hmajor (n : ℕ) (x : ℂ) (hx : x ∈ closedBall z₀ r) :
      ‖g x‖ ≤ (2 * M * K ^ n / (Nat.factorial (n + 1) : ℝ)) * ‖x - z₀‖ ^ (n + 1) := by
    induction n generalizing x with
    | zero =>
      have hh := norm_sub_le (v x - w₀) (W x - w₀)
      rw [sub_sub_sub_cancel_right] at hh
      simp only [pow_zero, mul_one, zero_add, Nat.factorial_one, Nat.cast_one, div_one, pow_one]
      dsimp [g]
      linarith [hvb x (hsub hx), hWbound x (hsub hx)]
    | succ n ih =>
      have hb (y : ℂ) (hy : y ∈ closedBall z₀ r) : ‖f (y, v y) - f (y, W y)‖ ≤
          (K * (2 * M * K ^ n / (Nat.factorial (n + 1) : ℝ))) * ‖y - z₀‖ ^ (n + 1) := by
        calc
          _ ≤ K * ‖g y‖ := hL y hy _ (graph_closed hr hvb y hy) _ (graph_closed hr hWbound y hy)
          _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (ih y hy) hK
      have h := radial_estimate (n + 1) hx hgd hb
      rw [iterate_majorant] at h
      simpa [hg0] using h
  let B (n : ℕ) := (2 * M * ‖z - z₀‖) * ((K * ‖z - z₀‖) ^ n / (n.factorial : ℝ))
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (Real.summable_pow_div_factorial (K * ‖z - z₀‖)).tendsto_atTop_zero.const_mul
      (2 * M * ‖z - z₀‖)
  have hle (n : ℕ) : ‖g z‖ ≤ B n := by
    calc
      _ ≤ (2 * M * K ^ n / (Nat.factorial (n + 1) : ℝ)) * ‖z - z₀‖ ^ (n + 1) := hmajor n z hdz
      _ ≤ (2 * M * K ^ n / (n.factorial : ℝ)) * ‖z - z₀‖ ^ (n + 1) := by
        gcongr
        omega
      _ = B n := by dsimp [B]; rw [mul_pow, pow_succ ‖z - z₀‖]; ring
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (ge_of_tendsto hB (Eventually.of_forall hle)))
