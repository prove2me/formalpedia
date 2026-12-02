-- Prove2me | solution 1 for BOLDSelect.Balance.starvation_window_algebra
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T09:18:18.359798+00:00
-- url     : https://prove2.me/submissions/ed6b254f-5351-444b-9cbb-dddfad683dff

import Mathlib

namespace BOLDSelect.Balance

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {ι : Type*} (Y : Finset ι) (a lst lz bz uz β κ Rmax : ℝ) (b u : ι → ℝ)
    (ha : 0 < a) (hlst : 0 < lst) (hlz : 0 < lz) (hbz : 0 < bz) (hb : ∀ y ∈ Y, 0 < b y)
    (hu : ∀ y ∈ Y, 0 ≤ u y) (hκ : 0 < κ) (hR : 0 ≤ Rmax) (hβ : 0 ≤ β) (huz : 0 ≤ uz) :
    ∃ G0 G1 : ℝ, ∀ (t0 kst w : ℝ) (k ρp : ι → ℝ), 1 ≤ t0 → 0 ≤ w → 0 ≤ kst →
      (∀ y ∈ Y, 0 ≤ ρp y ∧ ρp y ≤ Rmax) →
      (∀ y ∈ Y, k y ≤ 1 + u y ^ 2 / b y *
        (ρp y * a * kst / lst ^ 2 + Rmax * bz / lz ^ 2 + w * t0 * (a / lst + bz / lz))) →
      kst ≤ a / lst * ∑ y ∈ Y, u y * k y / b y + a * (2 * uz + 1) / (2 * lst * bz) +
        a * β / lst →
      a ^ 2 / lst ^ 3 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2 ≤ 1 - κ →
      kst + ∑ y ∈ Y, k y + 1 ≤ G0 + G1 * w * t0 := by
  set P : ℝ := ∑ y ∈ Y, u y / b y with hP
  set U2 : ℝ := ∑ y ∈ Y, u y ^ 2 / b y with hU2
  set U3 : ℝ := ∑ y ∈ Y, u y ^ 3 / b y ^ 2 with hU3
  set c1 : ℝ := Rmax * bz / lz ^ 2 with hc1
  set c2 : ℝ := a / lst + bz / lz with hc2
  set c0 : ℝ := a * (2 * uz + 1) / (2 * lst * bz) + a * β / lst with hc0
  set A0 : ℝ := a / lst * (P + U3 * c1) + c0 with hA0
  set A1 : ℝ := a / lst * U3 * c2 with hA1
  have hP0 : 0 ≤ P := Finset.sum_nonneg (fun y hy => div_nonneg (hu y hy) (hb y hy).le)
  have hU20 : 0 ≤ U2 := Finset.sum_nonneg (fun y hy => div_nonneg (pow_nonneg (hu y hy) 2) (hb y hy).le)
  have hU30 : 0 ≤ U3 := Finset.sum_nonneg (fun y hy =>
    div_nonneg (pow_nonneg (hu y hy) 3) (pow_nonneg (hb y hy).le 2))
  have hc10 : 0 ≤ c1 := by positivity
  have hc20 : 0 ≤ c2 := by positivity
  have hc00 : 0 ≤ c0 := by positivity
  have hA00 : 0 ≤ A0 := by positivity
  have hA10 : 0 ≤ A1 := by positivity
  refine ⟨1 + (Y.card : ℝ) + U2 * c1 + (1 + U2 * Rmax * a / lst ^ 2) * (A0 / κ),
    U2 * c2 + (1 + U2 * Rmax * a / lst ^ 2) * (A1 / κ), ?_⟩
  intro t0 kst w k ρp ht0 hw hkst hρ hk hkst2 hmarg
  have hwt : 0 ≤ w * t0 := by positivity
  -- weighted sum bound
  have hwsum : ∑ y ∈ Y, u y * k y / b y ≤
      P + kst * (a / lst ^ 2 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2) + U3 * (c1 + w * t0 * c2) := by
    have hterm : ∀ y ∈ Y, u y * k y / b y ≤ u y / b y +
        kst * (a / lst ^ 2 * (u y ^ 3 * ρp y / b y ^ 2)) + u y ^ 3 / b y ^ 2 * (c1 + w * t0 * c2) := by
      intro y hy
      have hby := hb y hy
      have huy := hu y hy
      have h1 := hk y hy
      have h2 : u y * k y / b y ≤ u y / b y * (1 + u y ^ 2 / b y *
          (ρp y * a * kst / lst ^ 2 + c1 + w * t0 * c2)) := by
        rw [show u y * k y / b y = u y / b y * k y by ring]
        exact mul_le_mul_of_nonneg_left h1 (div_nonneg huy hby.le)
      refine h2.trans (le_of_eq ?_)
      field_simp
      ring
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have hkst3 : kst ≤ a / lst * (P + kst * (a / lst ^ 2 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2) +
      U3 * (c1 + w * t0 * c2)) + c0 := by
    refine hkst2.trans ?_
    rw [hc0]
    have := mul_le_mul_of_nonneg_left hwsum (div_nonneg ha.le hlst.le)
    linarith
  have hmarg' : a / lst * (kst * (a / lst ^ 2 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2)) ≤
      kst * (1 - κ) := by
    have e : a / lst * (kst * (a / lst ^ 2 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2)) =
        kst * (a ^ 2 / lst ^ 3 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hmarg hkst
  have hκk : κ * kst ≤ A0 + A1 * (w * t0) := by
    rw [hA0, hA1]
    have e : a / lst * (P + kst * (a / lst ^ 2 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2) +
        U3 * (c1 + w * t0 * c2)) = a / lst * (kst * (a / lst ^ 2 * ∑ y ∈ Y, u y ^ 3 * ρp y / b y ^ 2))
        + a / lst * (P + U3 * c1) + a / lst * U3 * c2 * (w * t0) := by ring
    rw [e] at hkst3
    linarith
  have hkst4 : kst ≤ A0 / κ + A1 / κ * (w * t0) := by
    have e : A0 / κ + A1 / κ * (w * t0) = (A0 + A1 * (w * t0)) / κ := by field_simp
    rw [e, le_div_iff₀ hκ]; linarith
  -- sum of the `k y`
  have hksum : ∑ y ∈ Y, k y ≤ Y.card + U2 * (Rmax * a * kst / lst ^ 2 + c1 + w * t0 * c2) := by
    have hterm : ∀ y ∈ Y, k y ≤ 1 + u y ^ 2 / b y * (Rmax * a * kst / lst ^ 2 + c1 + w * t0 * c2) := by
      intro y hy
      refine (hk y hy).trans ?_
      have hq : 0 ≤ u y ^ 2 / b y := div_nonneg (pow_nonneg (hu y hy) 2) (hb y hy).le
      have : ρp y * a * kst / lst ^ 2 ≤ Rmax * a * kst / lst ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have := (hρ y hy).2
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this ha.le) hkst
      have h6 := mul_le_mul_of_nonneg_left
        (show ρp y * a * kst / lst ^ 2 + c1 + w * t0 * c2 ≤ Rmax * a * kst / lst ^ 2 + c1 + w * t0 * c2
          by linarith) hq
      linarith
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← hU2]
    simp
  have hcoef : 0 ≤ 1 + U2 * Rmax * a / lst ^ 2 := by positivity
  have h5 := mul_le_mul_of_nonneg_left hkst4 hcoef
  have e1 : U2 * (Rmax * a * kst / lst ^ 2 + c1 + w * t0 * c2) =
      U2 * Rmax * a / lst ^ 2 * kst + U2 * c1 + U2 * c2 * (w * t0) := by ring
  rw [e1] at hksum
  have e2 : (1 + U2 * Rmax * a / lst ^ 2) * (A0 / κ + A1 / κ * (w * t0)) =
      (1 + U2 * Rmax * a / lst ^ 2) * (A0 / κ) + (1 + U2 * Rmax * a / lst ^ 2) * (A1 / κ) * (w * t0) := by ring
  rw [e2] at h5
  have e3 : (1 + (Y.card : ℝ) + U2 * c1 + (1 + U2 * Rmax * a / lst ^ 2) * (A0 / κ)) +
      (U2 * c2 + (1 + U2 * Rmax * a / lst ^ 2) * (A1 / κ)) * w * t0 =
      1 + (Y.card : ℝ) + U2 * c1 + U2 * c2 * (w * t0) + ((1 + U2 * Rmax * a / lst ^ 2) * (A0 / κ) +
        (1 + U2 * Rmax * a / lst ^ 2) * (A1 / κ) * (w * t0)) := by ring
  rw [e3]
  have e4 : (1 + U2 * Rmax * a / lst ^ 2) * kst = kst + U2 * Rmax * a / lst ^ 2 * kst := by ring
  rw [e4] at h5
  linarith


