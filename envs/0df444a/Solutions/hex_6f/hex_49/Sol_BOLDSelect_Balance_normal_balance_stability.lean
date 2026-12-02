-- Prove2me | solution 1 for BOLDSelect.Balance.normal_balance_stability
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:51:22.209524+00:00
-- url     : https://prove2.me/submissions/73fcb506-a069-471f-8a16-a8a53e5e3707

import Mathlib

open Filter Topology
open scoped NNReal

namespace BOLDSelect.Balance

lemma s1_lin (a v : ℝ) : HasDerivAt (fun t : ℝ => a + t * v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add a

lemma s1_G_deriv (a b sa sb va vb d : ℝ) (ha : 0 < a) (hb : 0 < b) (hsa : 0 < sa) (hsb : 0 < sb) :
    HasDerivAt (fun t : ℝ => d / (sa / (a + t * va) + sb / (b + t * vb)))
      (d * (sa * va / a ^ 2 + sb * vb / b ^ 2) / (sa / a + sb / b) ^ 2) 0 := by
  have ha' : a + 0 * va ≠ 0 := by rw [zero_mul, add_zero]; exact ha.ne'
  have hb' : b + 0 * vb ≠ 0 := by rw [zero_mul, add_zero]; exact hb.ne'
  have h1 := (hasDerivAt_const (0 : ℝ) sa).div (s1_lin a va) ha'
  have h2 := (hasDerivAt_const (0 : ℝ) sb).div (s1_lin b vb) hb'
  have hD : sa / (a + 0 * va) + sb / (b + 0 * vb) ≠ 0 := by
    rw [zero_mul, add_zero, zero_mul, add_zero]; positivity
  have := (hasDerivAt_const (0 : ℝ) d).div (h1.add h2) hD
  refine this.congr_deriv ?_
  simp only [Pi.add_apply, Pi.div_apply, zero_mul, add_zero, zero_sub]
  field_simp
  ring

lemma s1_sq_deriv (a v sx : ℝ) :
    HasDerivAt (fun t : ℝ => (a + t * v) ^ 2 / sx) (2 * a * v / sx) 0 := by
  refine (((s1_lin a v).pow 2).div_const sx).congr_deriv ?_
  simp only [zero_mul, add_zero]; push_cast; ring

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0)
    (μ : Fin M → ℝ) (xstar : Fin M) (hμ : ∀ x, x ≠ xstar → μ x ≠ μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (h1 : ∑ x, α x = 1)
    (h7 : α xstar ^ 2 / (s xstar : ℝ) = ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / (s x : ℝ))
    (h8 : ∀ x y, x ≠ xstar → y ≠ xstar →
        (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) =
        (μ y - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s y : ℝ) / α y))
    (z : Fin M) (hz : z ≠ xstar) :
    ∃ K r : ℝ, 0 < r ∧ ∀ p : Fin M → ℝ, (∀ x, |p x - α x| < r) → ∀ x,
      |p x - α x| ≤ K * (|∑ x, p x - 1| +
        |p xstar ^ 2 / (s xstar : ℝ) - ∑ x ∈ Finset.univ.erase xstar, p x ^ 2 / (s x : ℝ)| +
        ∑ x ∈ Finset.univ.erase xstar,
          |(μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s x : ℝ) / p x) -
            (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s z : ℝ) / p z)|) := by
  classical
  have hsp : ∀ x, (0 : ℝ) < s x := fun x =>
    lt_of_le_of_ne (s x).2 (fun h => hs x (by exact_mod_cast h.symm))
  set G : Fin M → (Fin M → ℝ) → ℝ := fun x p =>
    (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s x : ℝ) / p x) with hG
  set Φ : (Fin M → ℝ) → (Fin M → ℝ) := fun p i =>
    if i = xstar then ∑ x, p x - 1
    else if i = z then p xstar ^ 2 / (s xstar : ℝ) - ∑ x ∈ Finset.univ.erase xstar, p x ^ 2 / (s x : ℝ)
    else G i p - G z p with hΦ
  have hne : ∀ x, α x ≠ 0 := fun x => (hα x).ne'
  have hDne : ∀ x, (s xstar : ℝ) / α xstar + (s x : ℝ) / α x ≠ 0 := fun x => by
    have := hsp xstar; have := hsp x; have := hα xstar; have := hα x; positivity
  have hcd : ContDiffAt ℝ 1 Φ α := by
    rw [contDiffAt_pi]
    intro i
    by_cases hi1 : i = xstar
    · simp only [hΦ, if_pos hi1]; fun_prop
    by_cases hi2 : i = z
    · simp only [hΦ, if_neg hi1, if_pos hi2]; fun_prop
    · simp only [hΦ, if_neg hi1, if_neg hi2, hG]
      have a1 := hne xstar; have a2 := hne i; have a3 := hne z; have a4 := hDne i
      have a5 := hDne z
      fun_prop (disch := assumption)
  have hΦα : Φ α = 0 := by
    funext i
    by_cases hi1 : i = xstar
    · simp only [hΦ, hi1, ↓reduceIte, Pi.zero_apply, h1, sub_self]
    by_cases hi2 : i = z
    · simp only [hΦ, hi2, hz, ↓reduceIte, Pi.zero_apply]; rw [h7, sub_self]
    · simp only [hΦ, hi1, hi2, ↓reduceIte, Pi.zero_apply, hG]; rw [h8 i z hi1 hz, sub_self]
  have hstrict := hcd.hasStrictFDerivAt (by norm_num)
  set f' := fderiv ℝ Φ α with hf'
  have hline : ∀ v : Fin M → ℝ, ∀ i, HasDerivAt (fun t : ℝ => Φ (α + t • v) i) (f' v i) 0 := by
    intro v i
    have hl : HasDerivAt (fun t : ℝ => α + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add α
    have := hstrict.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    exact hasDerivAt_pi.1 this i
  have hpt : ∀ v : Fin M → ℝ, ∀ t : ℝ, ∀ x, (α + t • v) x = α x + t * v x := fun v t x => by
    simp [smul_eq_mul]
  -- components of the derivative
  have hc0 : ∀ v : Fin M → ℝ, f' v xstar = ∑ x, v x := by
    intro v
    have h := hline v xstar
    simp only [hΦ, ↓reduceIte, hpt] at h
    have h' : HasDerivAt (fun t : ℝ => ∑ x, (α x + t * v x) - 1) (∑ x, v x) 0 :=
      (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ => s1_lin (α x) (v x))).sub_const 1
    exact h.unique h'
  have hcz : ∀ v : Fin M → ℝ, f' v z = 2 * α xstar * v xstar / s xstar -
      ∑ x ∈ Finset.univ.erase xstar, 2 * α x * v x / s x := by
    intro v
    have h := hline v z
    simp only [hΦ, hz, ↓reduceIte, hpt] at h
    have h' := (s1_sq_deriv (α xstar) (v xstar) (s xstar)).sub
      (HasDerivAt.fun_sum (u := Finset.univ.erase xstar)
        (fun x _ => s1_sq_deriv (α x) (v x) (s x)))
    exact h.unique h'
  set Gd : (Fin M → ℝ) → Fin M → ℝ := fun v x => (μ x - μ xstar) ^ 2 *
      ((s xstar : ℝ) * v xstar / α xstar ^ 2 + (s x : ℝ) * v x / α x ^ 2) /
      ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) ^ 2 with hGd
  have hci : ∀ v : Fin M → ℝ, ∀ i, i ≠ xstar → i ≠ z → f' v i = Gd v i - Gd v z := by
    intro v i hi1 hi2
    have h := hline v i
    simp only [hΦ, hi1, hi2, ↓reduceIte, hG, hpt] at h
    have h' := (s1_G_deriv (α xstar) (α i) (s xstar) (s i) (v xstar) (v i) ((μ i - μ xstar) ^ 2)
      (hα xstar) (hα i) (hsp xstar) (hsp i)).sub
      (s1_G_deriv (α xstar) (α z) (s xstar) (s z) (v xstar) (v z) ((μ z - μ xstar) ^ 2)
      (hα xstar) (hα z) (hsp xstar) (hsp z))
    exact h.unique h'
  -- injectivity of the derivative
  have hzE : z ∈ Finset.univ.erase xstar := Finset.mem_erase.2 ⟨hz, Finset.mem_univ _⟩
  have hδne : ∀ x, x ≠ xstar → μ x - μ xstar ≠ 0 := fun x hx => sub_ne_zero.2 (hμ x hx)
  have hDpos : ∀ x, 0 < (s xstar : ℝ) / α xstar + (s x : ℝ) / α x := fun x => by
    have := hsp xstar; have := hsp x; have := hα xstar; have := hα x; positivity
  set Λ := (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s z : ℝ) / α z) with hΛ
  have hΛpos : 0 < Λ := by
    have := hδne z hz; have := hDpos z; positivity
  have hlev : ∀ x, x ≠ xstar →
      (μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x) = Λ :=
    fun x hx => h8 x z hx hz
  have hinj : ∀ v, f' v = 0 → v = 0 := by
    intro v hv
    have e0 : ∑ x, v x = 0 := by rw [← hc0 v, hv]; rfl
    have e7 : 2 * α xstar * v xstar / s xstar -
        ∑ x ∈ Finset.univ.erase xstar, 2 * α x * v x / s x = 0 := by rw [← hcz v, hv]; rfl
    set c := (s xstar : ℝ) * v xstar / α xstar ^ 2 with hc
    set m := (c + (s z : ℝ) * v z / α z ^ 2) / (μ z - μ xstar) ^ 2 with hm
    have hGd' : ∀ x, x ≠ xstar →
        Gd v x = Λ ^ 2 * ((c + (s x : ℝ) * v x / α x ^ 2) / (μ x - μ xstar) ^ 2) := by
      intro x hx
      rw [← hlev x hx]
      have h1 := (hDpos x).ne'
      have h2 := hδne x hx
      have h3 := hne xstar
      have h4 := hne x
      simp only [hGd, hc]
      field_simp
    have hA : ∀ x, x ≠ xstar → (c + (s x : ℝ) * v x / α x ^ 2) / (μ x - μ xstar) ^ 2 = m := by
      intro x hx
      by_cases hxz : x = z
      · rw [hxz]
      · have h := hci v x hx hxz
        rw [hv, Pi.zero_apply, hGd' x hx, hGd' z hz] at h
        have hΛ2 : Λ ^ 2 ≠ 0 := by positivity
        have := mul_left_cancel₀ hΛ2 (sub_eq_zero.1 h.symm)
        rw [this]
    have hvx : ∀ x, x ≠ xstar → v x = α x ^ 2 * (m * (μ x - μ xstar) ^ 2 - c) / s x := by
      intro x hx
      have h := (div_eq_iff (pow_ne_zero 2 (hδne x hx))).1 (hA x hx)
      have h' : (s x : ℝ) * v x / α x ^ 2 = m * (μ x - μ xstar) ^ 2 - c := by linarith
      rw [div_eq_iff (pow_ne_zero 2 (hne x))] at h'
      rw [eq_div_iff (hsp x).ne']
      linarith
    have hvs : v xstar = c * α xstar ^ 2 / s xstar := by
      have := hsp xstar; have := hne xstar
      simp only [hc]; field_simp
    -- total count equation
    have hsum : ∑ x ∈ Finset.univ.erase xstar, v x =
        m * ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 * (μ x - μ xstar) ^ 2 / s x -
          c * ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / s x := by
      rw [Finset.sum_congr rfl (fun x hx => hvx x (Finset.ne_of_mem_erase hx)),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun x _ => by ring)
    have hS2 : 0 < ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 * (μ x - μ xstar) ^ 2 / s x := by
      apply Finset.sum_pos (fun x hx => ?_) ⟨z, hzE⟩
      have := hδne x (Finset.ne_of_mem_erase hx); have := hα x; have := hsp x; positivity
    have hm0 : m = 0 := by
      have h := e0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ xstar), hsum, hvs] at h
      have h7' : c * α xstar ^ 2 / s xstar = c * ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 / s x := by
        rw [mul_div_assoc, h7]
      have : m * ∑ x ∈ Finset.univ.erase xstar, α x ^ 2 * (μ x - μ xstar) ^ 2 / s x = 0 := by
        linarith
      rcases mul_eq_zero.1 this with h | h
      · exact h
      · exact absurd h hS2.ne'
    have hsum7 : ∑ x ∈ Finset.univ.erase xstar, 2 * α x * v x / s x =
        -(2 * c) * ∑ x ∈ Finset.univ.erase xstar, α x ^ 3 / (s x : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [hvx x (Finset.ne_of_mem_erase hx)]),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [hm0]
      have := hsp x
      field_simp
      ring
    have hS3 : 0 ≤ ∑ x ∈ Finset.univ.erase xstar, α x ^ 3 / (s x : ℝ) ^ 2 :=
      Finset.sum_nonneg (fun x _ => by have := hα x; positivity)
    have hc0' : c = 0 := by
      rw [hsum7, hvs] at e7
      have e : 2 * α xstar * (c * α xstar ^ 2 / s xstar) / s xstar =
          2 * c * (α xstar ^ 3 / (s xstar : ℝ) ^ 2) := by
        have := hsp xstar; field_simp
      rw [e] at e7
      have : 2 * c * (α xstar ^ 3 / (s xstar : ℝ) ^ 2 +
          ∑ x ∈ Finset.univ.erase xstar, α x ^ 3 / (s x : ℝ) ^ 2) = 0 := by linarith
      have hpos : 0 < α xstar ^ 3 / (s xstar : ℝ) ^ 2 +
          ∑ x ∈ Finset.univ.erase xstar, α x ^ 3 / (s x : ℝ) ^ 2 := by
        have := hα xstar; have := hsp xstar; positivity
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact absurd h hpos.ne'
    funext x
    by_cases hx : x = xstar
    · rw [hx, hvs, hc0']; simp
    · rw [hvx x hx, hm0, hc0']; simp
  -- antilipschitz estimate
  have hinj' : Function.Injective f' := by
    intro v w hvw
    have := hinj (v - w) (by rw [map_sub, hvw, sub_self])
    exact sub_eq_zero.1 this
  set e := LinearEquiv.ofInjectiveEndo (f' : (Fin M → ℝ) →ₗ[ℝ] (Fin M → ℝ)) hinj' with he
  set E := LinearEquiv.toContinuousLinearEquiv e with hE
  set K0 := ‖(E.symm : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ))‖ with hK0
  have hK00 : 0 ≤ K0 := norm_nonneg _
  have hanti : ∀ v, ‖v‖ ≤ K0 * ‖f' v‖ := by
    intro v
    have h := (E.symm : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)).le_opNorm (E v)
    have h1 : (E.symm : (Fin M → ℝ) →L[ℝ] (Fin M → ℝ)) (E v) = v := E.symm_apply_apply v
    have h2 : E v = f' v := rfl
    rw [h1, h2] at h
    exact h
  set c0 : ℝ := 1 / (2 * (K0 + 1)) with hc0def
  have hc0pos : 0 < c0 := by positivity
  obtain ⟨S, hS, happ⟩ := hstrict.approximates_deriv_on_nhds (c := ⟨c0, hc0pos.le⟩)
    (Or.inr (NNReal.coe_pos.1 hc0pos))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hS
  set R : (Fin M → ℝ) → ℝ := fun p => |∑ x, p x - 1| +
        |p xstar ^ 2 / (s xstar : ℝ) - ∑ x ∈ Finset.univ.erase xstar, p x ^ 2 / (s x : ℝ)| +
        ∑ x ∈ Finset.univ.erase xstar,
          |(μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s x : ℝ) / p x) -
            (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s z : ℝ) / p z)| with hR
  refine ⟨2 * K0, r, hr, ?_⟩
  intro p hp x
  have hpS : p ∈ S := by
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hr).2 (fun i => ?_)
    rw [Pi.sub_apply, Real.norm_eq_abs]; exact hp i
  have hαS : α ∈ S := hsub (Metric.mem_ball_self hr)
  have h := happ p hpS α hαS
  rw [hΦα, sub_zero] at h
  have hn1 : ‖f' (p - α)‖ ≤ ‖Φ p‖ + c0 * ‖p - α‖ := by
    calc ‖f' (p - α)‖ = ‖Φ p - (Φ p - f' (p - α))‖ := by congr 1; abel
      _ ≤ ‖Φ p‖ + ‖Φ p - f' (p - α)‖ := norm_sub_le _ _
      _ ≤ ‖Φ p‖ + c0 * ‖p - α‖ := by
          have : ‖Φ p - f' (p - α)‖ ≤ c0 * ‖p - α‖ := h
          linarith
  have hn2 := hanti (p - α)
  have hKc : K0 * c0 ≤ 1 / 2 := by
    rw [hc0def, mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have hfin : ‖p - α‖ ≤ 2 * K0 * ‖Φ p‖ := by
    have k1 := mul_le_mul_of_nonneg_left hn1 hK00
    have k2 : K0 * (c0 * ‖p - α‖) ≤ 1 / 2 * ‖p - α‖ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hKc (norm_nonneg _)
    nlinarith
  have hcomp : |p x - α x| ≤ ‖p - α‖ := by
    have := norm_le_pi_norm (p - α) x
    rwa [Pi.sub_apply, Real.norm_eq_abs] at this
  have hR0 : 0 ≤ R p := by simp only [hR]; positivity
  have hΦn : ‖Φ p‖ ≤ R p := by
    refine (pi_norm_le_iff_of_nonneg hR0).2 (fun i => ?_)
    rw [Real.norm_eq_abs]
    have hsum0 : 0 ≤ ∑ x ∈ Finset.univ.erase xstar,
          |(μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s x : ℝ) / p x) -
            (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s z : ℝ) / p z)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    by_cases hi1 : i = xstar
    · simp only [hΦ, hi1, ↓reduceIte, hR]
      have := abs_nonneg (p xstar ^ 2 / (s xstar : ℝ) - ∑ x ∈ Finset.univ.erase xstar, p x ^ 2 / (s x : ℝ))
      linarith
    by_cases hi2 : i = z
    · simp only [hΦ, hi2, hz, ↓reduceIte, hR]
      have := abs_nonneg (∑ x, p x - 1)
      linarith
    · simp only [hΦ, hi1, hi2, ↓reduceIte, hR, hG]
      have hiE : i ∈ Finset.univ.erase xstar := Finset.mem_erase.2 ⟨hi1, Finset.mem_univ _⟩
      have := Finset.single_le_sum (f := fun x =>
          |(μ x - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s x : ℝ) / p x) -
            (μ z - μ xstar) ^ 2 / ((s xstar : ℝ) / p xstar + (s z : ℝ) / p z)|)
        (fun _ _ => abs_nonneg _) hiE
      have := abs_nonneg (∑ x, p x - 1)
      have := abs_nonneg (p xstar ^ 2 / (s xstar : ℝ) - ∑ x ∈ Finset.univ.erase xstar, p x ^ 2 / (s x : ℝ))
      linarith
  calc |p x - α x| ≤ ‖p - α‖ := hcomp
    _ ≤ 2 * K0 * ‖Φ p‖ := hfin
    _ ≤ 2 * K0 * R p := mul_le_mul_of_nonneg_left hΦn (by positivity)


