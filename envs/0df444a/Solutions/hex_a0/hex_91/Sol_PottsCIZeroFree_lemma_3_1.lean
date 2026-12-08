-- Prove2me | solution 1 for PottsCIZeroFree.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @ANON CHIHAYA
-- created : 2026-12-08T09:06:09.398699+00:00
-- url     : https://prove2.me/submissions/495d33ff-9403-4c51-a418-67345c54eb83

import Mathlib
import Definitions.hex_7b.hex_7a.Def_mm_transport

open Classical

namespace PottsCIZeroFree

/-- Numerical bound `e^{1/4} ≤ 4/3`. -/
theorem l31_exp_quarter_le : Real.exp (1 / 4) ≤ 4 / 3 := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : Real.exp 1 = Real.exp (1 / 4) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : (4 / 3 : ℝ) ^ 4 < Real.exp (1 / 4) ^ 4 :=
    pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
  have h3 := Real.exp_one_lt_d9
  rw [h1] at h3
  norm_num at h2 h3
  linarith

/-- `exp` is `4/3`-Lipschitz on the closed disc of radius `1/4`. -/
theorem l31_exp_lip {a b : ℂ} (ha : ‖a‖ ≤ 1 / 4) (hb : ‖b‖ ≤ 1 / 4) :
    ‖Complex.exp a - Complex.exp b‖ ≤ 4 / 3 * ‖a - b‖ := by
  refine (convex_closedBall (0 : ℂ) (1 / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.exp) (f' := Complex.exp) (C := 4 / 3)
    (fun z _ => (Complex.hasDerivAt_exp z).hasDerivWithinAt) ?_
    (by simpa using hb) (by simpa using ha)
  intro z hz
  rw [Complex.norm_exp]
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have hre : z.re ≤ 1 / 4 := (Complex.re_le_norm z).trans hz
  calc Real.exp z.re ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hre
    _ ≤ 4 / 3 := l31_exp_quarter_le

/-- The principal logarithm is `3/2`-Lipschitz on the closed disc `|w - 1| ≤ 1/3`. -/
theorem l31_log_lip {w₀ w₁ : ℂ} (h0 : ‖w₀ - 1‖ ≤ 1 / 3) (h1 : ‖w₁ - 1‖ ≤ 1 / 3) :
    ‖Complex.log w₀ - Complex.log w₁‖ ≤ 3 / 2 * ‖w₀ - w₁‖ := by
  have hre : ∀ z ∈ Metric.closedBall (1 : ℂ) (1 / 3), 2 / 3 ≤ z.re := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have := Complex.abs_re_le_norm (z - 1)
    rw [Complex.sub_re, Complex.one_re] at this
    have := neg_abs_le (z.re - 1)
    linarith
  refine (convex_closedBall (1 : ℂ) (1 / 3)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.log) (f' := fun z => z⁻¹) (C := 3 / 2)
    (fun z hz => (Complex.hasDerivAt_log
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hre z hz])))).hasDerivWithinAt) ?_
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h1)
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact h0)
  intro z hz
  have h2 : 2 / 3 ≤ ‖z‖ := (hre z hz).trans (Complex.re_le_norm z)
  rw [norm_inv]
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- An average of `exp u` with `|u| ≤ 1/4` lies in the disc `|w - 1| ≤ 1/3`. -/
theorem l31_avg_near_one {X : Type*} [Fintype X] (ν : X → ℝ) (hν : MarkovMixing.IsDist ν)
    (u : X → ℂ) (hu : ∀ ξ, ‖u ξ‖ ≤ 1 / 4) :
    ‖(∑ ξ, (ν ξ : ℂ) * Complex.exp (u ξ)) - 1‖ ≤ 1 / 3 := by
  have hsum : (∑ ξ, (ν ξ : ℂ)) = 1 := by
    rw [← Complex.ofReal_sum, hν.2, Complex.ofReal_one]
  have hrw : (∑ ξ, (ν ξ : ℂ) * Complex.exp (u ξ)) - 1 =
      ∑ ξ, (ν ξ : ℂ) * (Complex.exp (u ξ) - 1) := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  rw [hrw]
  calc ‖∑ ξ, (ν ξ : ℂ) * (Complex.exp (u ξ) - 1)‖
        ≤ ∑ ξ, ‖(ν ξ : ℂ) * (Complex.exp (u ξ) - 1)‖ := norm_sum_le _ _
    _ ≤ ∑ ξ, ν ξ * (1 / 3) := by
      apply Finset.sum_le_sum
      intro ξ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν.1 ξ)]
      apply mul_le_mul_of_nonneg_left _ (hν.1 ξ)
      have h := l31_exp_lip (hu ξ) (b := 0) (by simp)
      rw [Complex.exp_zero, sub_zero] at h
      linarith [hu ξ]
    _ = 1 / 3 := by rw [← Finset.sum_mul, hν.2]; ring

/-- Coupling bound for the difference of two averages. -/
theorem l31_coupling_bound {X : Type*} [Fintype X] [MetricSpace X]
    (ν₀ ν₁ : X → ℝ) (q : X × X → ℝ) (hq : MarkovMixing.IsCoupling ν₀ ν₁ q)
    (u u' : X → ℂ) (A γ : ℝ) (hu : ∀ ξ, ‖u ξ‖ ≤ 1 / 4) (hu' : ∀ ξ, ‖u' ξ‖ ≤ 1 / 4)
    (hdiff : ∀ x y, ‖u x - u' y‖ ≤ A * dist x y + 2 * γ) :
    ‖(∑ ξ, (ν₀ ξ : ℂ) * Complex.exp (u ξ)) - ∑ ξ, (ν₁ ξ : ℂ) * Complex.exp (u' ξ)‖ ≤
      4 / 3 * (A * ∑ p : X × X, dist p.1 p.2 * q p + 2 * γ) := by
  obtain ⟨⟨hq0, hq1⟩, hm0, hm1⟩ := hq
  have e0 : (∑ ξ, (ν₀ ξ : ℂ) * Complex.exp (u ξ)) =
      ∑ p : X × X, (q p : ℂ) * Complex.exp (u p.1) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [← hm0 x, Complex.ofReal_sum, Finset.sum_mul]
  have e1 : (∑ ξ, (ν₁ ξ : ℂ) * Complex.exp (u' ξ)) =
      ∑ p : X × X, (q p : ℂ) * Complex.exp (u' p.2) := by
    rw [Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro y _
    rw [← hm1 y, Complex.ofReal_sum, Finset.sum_mul]
  rw [e0, e1, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p : X × X,
        ‖(q p : ℂ) * Complex.exp (u p.1) - (q p : ℂ) * Complex.exp (u' p.2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p : X × X, q p * (4 / 3 * (A * dist p.1 p.2 + 2 * γ)) := by
      apply Finset.sum_le_sum
      intro p _
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq0 p)]
      apply mul_le_mul_of_nonneg_left _ (hq0 p)
      calc _ ≤ 4 / 3 * ‖u p.1 - u' p.2‖ := l31_exp_lip (hu _) (hu' _)
        _ ≤ _ := by have := hdiff p.1 p.2; linarith
    _ = 4 / 3 * (A * ∑ p : X × X, dist p.1 p.2 * q p + 2 * γ) := by
      have hpt : ∀ p : X × X, q p * (4 / 3 * (A * dist p.1 p.2 + 2 * γ)) =
          (4 / 3 * A) * (dist p.1 p.2 * q p) + (8 / 3 * γ) * q p := by
        intro p; ring
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1]
      ring

end PottsCIZeroFree

open PottsCIZeroFree in
theorem solution {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X] (ν₀ ν₁ : X → ℝ)
    (hν₀ : MarkovMixing.IsDist ν₀) (hν₁ : MarkovMixing.IsDist ν₁) (A γ : ℝ) (hA : 0 ≤ A)
    (hγ : γ ∈ Set.Icc (0 : ℝ) (1 / 8)) (h η η' : X → ℂ)
    (h10 : ∀ ξ ξ', ‖h ξ - h ξ'‖ ≤ A * dist ξ ξ')
    (h11 : ∀ ξ ξ', ‖h ξ - h ξ'‖ ≤ 1 / 8)
    (h12 : ∀ ξ, ‖η ξ‖ ≤ γ ∧ ‖η' ξ‖ ≤ γ) :
    (∑ ξ, (ν₀ ξ : ℂ) * Complex.exp (h ξ + η ξ)) ≠ 0 ∧
      (∑ ξ, (ν₁ ξ : ℂ) * Complex.exp (h ξ + η' ξ)) ≠ 0 ∧
      ∀ ξs : X,
        ‖Complex.log (∑ ξ, (ν₀ ξ : ℂ) * Complex.exp (h ξ - h ξs + η ξ)) -
            Complex.log (∑ ξ, (ν₁ ξ : ℂ) * Complex.exp (h ξ - h ξs + η' ξ))‖ ≤
          2 * A * MarkovMixing.transportDist (fun a b => dist a b) ν₀ ν₁ + 4 * γ := by
  obtain ⟨γ0, γ8⟩ := hγ
  have hu : ∀ ξs ξ, ‖h ξ - h ξs + η ξ‖ ≤ 1 / 4 := fun ξs ξ => by
    calc _ ≤ ‖h ξ - h ξs‖ + ‖η ξ‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add (h11 _ _) ((h12 ξ).1.trans γ8)
      _ = 1 / 4 := by norm_num
  have hu' : ∀ ξs ξ, ‖h ξ - h ξs + η' ξ‖ ≤ 1 / 4 := fun ξs ξ => by
    calc _ ≤ ‖h ξ - h ξs‖ + ‖η' ξ‖ := norm_add_le _ _
      _ ≤ 1 / 8 + 1 / 8 := add_le_add (h11 _ _) ((h12 ξ).2.trans γ8)
      _ = 1 / 4 := by norm_num
  have hne : ∀ (ν : X → ℝ), MarkovMixing.IsDist ν → ∀ (u : X → ℂ), (∀ ξ, ‖u ξ‖ ≤ 1 / 4) →
      (∑ ξ, (ν ξ : ℂ) * Complex.exp (u ξ)) ≠ 0 := by
    intro ν hν u hu hzero
    have := l31_avg_near_one ν hν u hu
    rw [hzero] at this
    norm_num at this
  have hX : Nonempty X := by
    by_contra hcon
    rw [not_nonempty_iff] at hcon
    have := hν₀.2
    simp at this
  obtain ⟨ξ0⟩ := hX
  have hfac : ∀ (ν : X → ℝ) (g : X → ℂ), (∑ ξ, (ν ξ : ℂ) * Complex.exp (h ξ + g ξ)) =
      Complex.exp (h ξ0) * ∑ ξ, (ν ξ : ℂ) * Complex.exp (h ξ - h ξ0 + g ξ) := by
    intro ν g
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ξ _
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hfac]; exact mul_ne_zero (Complex.exp_ne_zero _) (hne ν₀ hν₀ _ (hu ξ0))
  · rw [hfac]; exact mul_ne_zero (Complex.exp_ne_zero _) (hne ν₁ hν₁ _ (hu' ξ0))
  · intro ξs
    have hdiff : ∀ x y, ‖(h x - h ξs + η x) - (h y - h ξs + η' y)‖ ≤
        A * dist x y + 2 * γ := by
      intro x y
      have hxy : (h x - h ξs + η x) - (h y - h ξs + η' y) = (h x - h y) + η x - η' y := by
        ring
      rw [hxy]
      calc _ ≤ ‖(h x - h y) + η x‖ + ‖η' y‖ := norm_sub_le _ _
        _ ≤ ‖h x - h y‖ + ‖η x‖ + ‖η' y‖ := by gcongr; exact norm_add_le _ _
        _ ≤ A * dist x y + γ + γ := by
          gcongr
          · exact h10 x y
          · exact (h12 x).1
          · exact (h12 y).2
        _ = A * dist x y + 2 * γ := by ring
    have hcoup : ∀ q, MarkovMixing.IsCoupling ν₀ ν₁ q →
        ‖Complex.log (∑ ξ, (ν₀ ξ : ℂ) * Complex.exp (h ξ - h ξs + η ξ)) -
            Complex.log (∑ ξ, (ν₁ ξ : ℂ) * Complex.exp (h ξ - h ξs + η' ξ))‖ ≤
          2 * A * (∑ p : X × X, dist p.1 p.2 * q p) + 4 * γ := by
      intro q hq
      have h1 := l31_coupling_bound ν₀ ν₁ q hq _ _ A γ (hu ξs) (hu' ξs) hdiff
      have h2 := l31_log_lip (l31_avg_near_one ν₀ hν₀ _ (hu ξs))
        (l31_avg_near_one ν₁ hν₁ _ (hu' ξs))
      calc _ ≤ _ := h2
        _ ≤ 3 / 2 * (4 / 3 * (A * ∑ p : X × X, dist p.1 p.2 * q p + 2 * γ)) := by
          gcongr
        _ = _ := by ring
    have hprod : MarkovMixing.IsCoupling ν₀ ν₁ (fun p => ν₀ p.1 * ν₁ p.2) := by
      refine ⟨⟨fun p => mul_nonneg (hν₀.1 _) (hν₁.1 _), ?_⟩, ?_, ?_⟩
      · rw [Fintype.sum_prod_type]
        simp only [← Finset.mul_sum, hν₁.2, mul_one, hν₀.2]
      · intro x
        simp only [← Finset.mul_sum, hν₁.2, mul_one]
      · intro y
        simp only [← Finset.sum_mul, hν₀.2, one_mul]
    unfold MarkovMixing.transportDist
    rcases hA.eq_or_lt with hA0 | hApos
    · have := hcoup _ hprod
      rw [← hA0] at this ⊢
      simpa using this
    · have key : (‖Complex.log (∑ ξ, (ν₀ ξ : ℂ) * Complex.exp (h ξ - h ξs + η ξ)) -
            Complex.log (∑ ξ, (ν₁ ξ : ℂ) * Complex.exp (h ξ - h ξs + η' ξ))‖ - 4 * γ) /
            (2 * A) ≤
          sInf {e : ℝ | ∃ q : X × X → ℝ, MarkovMixing.IsCoupling ν₀ ν₁ q ∧
            e = ∑ p : X × X, dist p.1 p.2 * q p} := by
        refine le_csInf ⟨_, _, hprod, rfl⟩ ?_
        rintro e ⟨q, hq, rfl⟩
        rw [div_le_iff₀ (by linarith)]
        linarith [hcoup q hq]
      rw [div_le_iff₀ (by linarith)] at key
      linarith
