-- Prove2me | solution 1 for CortildKetels2026.lem_two_point
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:16:16.47878+00:00
-- url     : https://prove2.me/submissions/dc9fd034-9ec6-4a7e-bf62-91270495bf64

import Theorems.hex_1a.hex_12.Thm_CortildKetels2026_descent_lemma
import Theorems.hex_c2.hex_b1.Thm_CortildKetels2026_two_point_imp_PL

open CortildKetels2026
open scoped InnerProductSpace RealInnerProductSpace Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem ascent {f : E → ℝ} {L : ℝ} (hf : LSmooth L f) (u : E)
    (hg : 0 < ‖∇ f u‖) {h : ℝ} (hh : 0 ≤ h) :
    ∃ z, ‖z - u‖ = h ∧ f u + h * ‖∇ f u‖ - L / 2 * h ^ 2 ≤ f z := by
  have gneg (w : E) : ∇ (-f) w = -∇ f w := by
    simp only [gradient, fderiv_neg, map_neg]
  have hn : LSmooth L (-f) := by
    refine ⟨hf.1.neg, fun a b => ?_⟩
    rw [gneg, gneg, neg_sub_neg, norm_sub_rev]
    exact hf.2 a b
  let z := u + (h / ‖∇ f u‖) • ∇ f u
  have hz : z - u = (h / ‖∇ f u‖) • ∇ f u := add_sub_cancel_left _ _
  have he : ‖z - u‖ = h := by
    rw [hz, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ h / ‖∇ f u‖),
      div_mul_cancel₀ _ hg.ne']
  refine ⟨z, he, ?_⟩
  have hb := descent_lemma (-f) L hn u z
  rw [Pi.neg_apply, Pi.neg_apply, gneg, inner_neg_left, he, hz,
    real_inner_smul_self_right, ← mul_assoc, div_mul_cancel₀ _ hg.ne'] at hb
  linarith only [hb]

-- A polygonal ascent with segment length h attains any slope ν strictly below μ.
private theorem polygon {f : E → ℝ} {L μ : ℝ} (hf : LSmooth L f) (hPL : PLIneq μ f)
    (hL : 0 < L) (hμ : 0 < μ) (y : E) {q ν r : ℝ} (hq : 0 < q)
    (hy : q ^ 2 = 2 * μ * (f y - ⨅ w, f w)) (hν : 0 ≤ ν) (hlt : ν < μ) (hr : 0 ≤ r) :
    ∃ z, ‖z - y‖ ≤ r ∧ (q + ν * r) ^ 2 ≤ 2 * μ * (f z - ⨅ w, f w) := by
  have hpos : 0 < 2 * (μ - ν) * q := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt ((μ * L + ν ^ 2) * r / (2 * (μ - ν) * q))
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  let h := r / n
  have hh : 0 ≤ h := by unfold h; positivity
  have hsmall : (μ * L + ν ^ 2) * h ≤ 2 * (μ - ν) * q := by
    rw [show h = r / n from rfl, ← mul_div_assoc, div_le_iff₀ hn', mul_comm _ (n : ℝ)]
    exact ((div_lt_iff₀ hpos).mp hn).le
  have walk (k : ℕ) : ∃ z, ‖z - y‖ ≤ k * h ∧
      (q + ν * (k * h)) ^ 2 ≤ 2 * μ * (f z - ⨅ w, f w) := by
    induction k with
    | zero => exact ⟨y, by simp, by simp [hy]⟩
    | succ k ih =>
      obtain ⟨u, hu, hfu⟩ := ih
      let b := q + ν * (k * h)
      have hb : q ≤ b := le_add_of_nonneg_right (by positivity)
      have hg : b ≤ ‖∇ f u‖ := by
        have hsq : b ^ 2 ≤ ‖∇ f u‖ ^ 2 := hfu.trans (by
          rw [mul_comm]
          exact (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp (hPL.2 u))
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      obtain ⟨z, hz, hfz⟩ := ascent hf u (hq.trans_le (hb.trans hg)) hh
      refine ⟨z, ?_, ?_⟩
      · rw [Nat.cast_succ, add_mul, one_mul, add_comm]
        rw [← dist_eq_norm_sub] at hz hu ⊢
        exact (dist_triangle z u y).trans (add_le_add hz.le hu)
      · have hc := hsmall.trans (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 * (μ - ν)))
        have hstep : f u + h * b - L / 2 * h ^ 2 ≤ f z := by
          exact (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hg hh)) le_rfl).trans hfz
        rw [Nat.cast_succ, add_mul, one_mul, mul_add, ← add_assoc]
        change (b + ν * h) ^ 2 ≤ _
        change b ^ 2 ≤ _ at hfu
        linarith only [hfu, mul_le_mul_of_nonneg_right hc hh, mul_le_mul_of_nonneg_left hstep hμ.le]
  simpa only [show (n : ℝ) * h = r by unfold h; field_simp] using walk n

private theorem upper {f : E → ℝ} {L : ℝ} (hf : LSmooth L f) (hL : 0 < L) (x z : E) :
    f z ≤ f x + -‖∇ f x‖ ^ 2 / (2 * L) + L / 2 * ‖z - x + (1 / L) • ∇ f x‖ ^ 2 := by
  refine (descent_lemma f L hf x z).trans_eq ?_
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm (z - x), norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L)]
  field_simp
  ring

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (L μ : ℝ) (hf : LSmooth L f) (hb : BddBelow (Set.range f))
    (hμ : 0 < μ) (hμL : μ < L) :
    PLIneq μ f ↔ TwoPointPL L μ f := by
  refine ⟨?_, two_point_imp_PL f L μ hb hμ hμL⟩
  intro hPL x y
  have hL := hμ.trans hμL
  let q := Real.sqrt (2 * μ * (f y - ⨅ z, f z))
  let d := ‖y - x + (1 / L) • ∇ f x‖
  let A := -‖∇ f x‖ ^ 2 / (2 * L)
  change f y - f x + (max (q - L * d) 0) ^ 2 / (2 * (L - μ)) ≤ A + L / 2 * d ^ 2
  rcases le_or_gt (q - L * d) 0 with hn | hp
  · rw [max_eq_right hn, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    have hu : f y ≤ f x + A + L / 2 * d ^ 2 := upper hf hL x y
    linarith only [hu]
  rw [max_eq_left hp.le]
  have hd : 0 ≤ d := norm_nonneg _
  have hq : 0 < q := (mul_nonneg hL.le hd).trans_lt (sub_pos.mp hp)
  have hy : q ^ 2 = 2 * μ * (f y - ⨅ z, f z) :=
    Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr (ciInf_le hb y)))
  let r := (q - L * d) / (L - μ)
  have hr : 0 ≤ r := by unfold r; positivity
  let B := f x + A + L / 2 * (r + d) ^ 2
  have hbound : (q + μ * r) ^ 2 ≤ 2 * μ * (B - ⨅ w, f w) := by
    refine ContinuousWithinAt.closure_le (s := Set.Ico 0 μ) (x := μ)
      (f := fun t => (q + t * r) ^ 2) (g := fun _ => 2 * μ * (B - ⨅ w, f w))
      (by rw [closure_Ico hμ.ne]; exact ⟨hμ.le, le_rfl⟩) (by fun_prop) continuousWithinAt_const ?_
    rintro ν ⟨hν, hlt⟩
    obtain ⟨z, hz, hval⟩ := polygon hf hPL hL hμ y hq hy hν hlt hr
    have hd' : ‖z - x + (1 / L) • ∇ f x‖ ≤ r + d := by
      rw [show z - x + (1 / L) • ∇ f x = z - y + (y - x + (1 / L) • ∇ f x) by abel]
      exact (norm_add_le _ _).trans (add_le_add_left hz d)
    have hu : f z ≤ B := (upper hf hL x z).trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd' 2) (by positivity)) _)
    exact hval.trans (mul_le_mul_of_nonneg_left (sub_le_sub hu le_rfl) (by positivity))
  have hineq : f y + q * r + μ / 2 * r ^ 2 ≤ B := by
    apply le_of_mul_le_mul_left _ hμ
    linarith only [hbound, hy]
  have he : (q - L * d) ^ 2 / (2 * (L - μ)) =
      q * r + μ / 2 * r ^ 2 - L / 2 * ((r + d) ^ 2 - d ^ 2) := by
    unfold r
    have hne := (sub_pos.mpr hμL).ne'
    field_simp
    ring
  rw [he]
  unfold B at hineq
  linarith only [hineq]
