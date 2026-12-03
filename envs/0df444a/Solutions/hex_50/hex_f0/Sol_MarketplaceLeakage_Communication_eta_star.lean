-- Prove2me | solution 1 for MarketplaceLeakage.Communication.eta_star
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:12:12.777845+00:00
-- url     : https://prove2.me/submissions/dcaf5872-9f62-404e-8cfb-4bab68247515

import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem quadratic_lower_root
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hdisc : b ^ 2 - d ^ 2 = a * c) (hone : a - 2 * b + c < 0) :
    0 < (b - d) / a ∧ (b - d) / a < 1 ∧
      ∀ x : ℝ, x < 1 →
        (a * x ^ 2 - 2 * b * x + c ≤ 0 ↔ (b - d) / a ≤ x) := by
  have hdb : d < b := (sq_lt_sq₀ hd.le hb.le).mp (by
    nlinarith only [hdisc, mul_pos ha hc])
  have habsq : (a - b) ^ 2 < d ^ 2 := by
    nlinarith only [hdisc, mul_neg_of_pos_of_neg ha hone]
  have hab : -d < a - b ∧ a - b < d :=
    abs_lt_of_sq_lt_sq' habsq hd.le
  refine ⟨div_pos (sub_pos.mpr hdb) ha, (div_lt_one ha).mpr (by linarith), ?_⟩
  intro x hx
  have hleft : a * x - b - d < 0 := by
    have hax : a * x < a := by simpa using mul_lt_mul_of_pos_left hx ha
    linarith only [hax, hab.2]
  constructor
  · intro hpoly
    have hprod : (a * x - b - d) * (a * x - b + d) ≤ 0 := by
      nlinarith only [hdisc, mul_nonpos_of_nonneg_of_nonpos ha.le hpoly]
    have hright : 0 ≤ a * x - b + d := by
      by_contra hn
      have hpos := mul_pos_of_neg_of_neg hleft (lt_of_not_ge hn)
      linarith only [hprod, hpos]
    exact (div_le_iff₀ ha).mpr (by nlinarith only [hright])
  · intro hroot
    have hright : 0 ≤ a * x - b + d := by
      have h := (div_le_iff₀ ha).mp hroot
      nlinarith only [h]
    have hprod := mul_nonpos_of_nonpos_of_nonneg hleft.le hright
    have hapoly : a * (a * x ^ 2 - 2 * b * x + c) ≤ 0 := by
      nlinarith only [hprod, hdisc]
    by_contra hn
    have hpos := mul_pos ha (lt_of_not_ge hn)
    linarith only [hapoly, hpos]

theorem solution (v c : ℝ) (hvc : c < v) (hv : 0 < v) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) (hqv : c < q * v) :
    0 < (q * v * (2 - q) - c - q * Real.sqrt ((1 - q) * v * (v - c))) /
      (q * v * (3 * (1 - q) + q ^ 2) - c) ∧
    (q * v * (2 - q) - c - q * Real.sqrt ((1 - q) * v * (v - c))) /
      (q * v * (3 * (1 - q) + q ^ 2) - c) < 1 ∧
    ∀ η : ℝ, 0 ≤ η → η < 1 →
      ((1 - η + η * q) * ((1 - (2 - q) * η) * q * v / (1 - η) - c)
        ≤ η * q * (v - c) ↔
        (q * v * (2 - q) - c - q * Real.sqrt ((1 - q) * v * (v - c))) /
          (q * v * (3 * (1 - q) + q ^ 2) - c) ≤ η) := by
  let a := q * v * (3 * (1 - q) + q ^ 2) - c
  let b := q * v * (2 - q) - c
  let c₀ := q * v - c
  let z := Real.sqrt ((1 - q) * v * (v - c))
  let d := q * z
  have hqvpos : 0 < q * v := mul_pos hq0 hv
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have h2q : 0 < 2 - q := by linarith only [hq1]
  have hc₀ : 0 < c₀ := sub_pos.mpr hqv
  have ha_eq : a = c₀ + q * v * (1 - q) * (2 - q) := by
    dsimp [a, c₀]
    ring
  have hb_eq : b = c₀ + q * v * (1 - q) := by
    dsimp [b, c₀]
    ring
  have ha : 0 < a := by
    rw [ha_eq]
    exact add_pos hc₀ (mul_pos (mul_pos hqvpos h1q) h2q)
  have hb : 0 < b := by
    rw [hb_eq]
    exact add_pos hc₀ (mul_pos hqvpos h1q)
  have hrad : 0 < (1 - q) * v * (v - c) :=
    mul_pos (mul_pos h1q hv) (sub_pos.mpr hvc)
  have hz : 0 < z := Real.sqrt_pos.mpr hrad
  have hzsq : z ^ 2 = (1 - q) * v * (v - c) := Real.sq_sqrt hrad.le
  have hd : 0 < d := mul_pos hq0 hz
  have hdisc : b ^ 2 - d ^ 2 = a * c₀ := by
    have hsq := congrArg (fun t : ℝ => q ^ 2 * t) hzsq
    change (q * v * (2 - q) - c) ^ 2 - (q * z) ^ 2 =
      (q * v * (3 * (1 - q) + q ^ 2) - c) * (q * v - c)
    nlinarith only [hsq]
  have hone_eq : a - 2 * b + c₀ = -(q ^ 2 * v * (1 - q)) := by
    dsimp [a, b, c₀]
    ring
  have hone : a - 2 * b + c₀ < 0 := by
    rw [hone_eq]
    exact neg_lt_zero.mpr (mul_pos (mul_pos (pow_pos hq0 2) hv) h1q)
  have hroots := quadratic_lower_root a b c₀ d ha hb hc₀ hd hdisc hone
  change 0 < (b - d) / a ∧ (b - d) / a < 1 ∧ _
  refine ⟨hroots.1, hroots.2.1, ?_⟩
  intro η _ hη1
  have hden : 0 < 1 - η := sub_pos.mpr hη1
  have hden_ne : 1 - η ≠ 0 := ne_of_gt hden
  have hpoly_eq :
      ((1 - η + η * q) * ((1 - (2 - q) * η) * q * v / (1 - η) - c)
        - η * q * (v - c)) * (1 - η) = a * η ^ 2 - 2 * b * η + c₀ := by
    dsimp [a, b, c₀]
    field_simp [hden_ne] <;> ring
  have hsign :
      (1 - η + η * q) * ((1 - (2 - q) * η) * q * v / (1 - η) - c)
        ≤ η * q * (v - c) ↔ a * η ^ 2 - 2 * b * η + c₀ ≤ 0 := by
    constructor
    · intro h
      have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hden.le
      rwa [hpoly_eq] at hm
    · intro h
      by_contra hn
      have hm := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hden
      rw [hpoly_eq] at hm
      exact (not_lt_of_ge h) hm
  exact hsign.trans (hroots.2.2 η hη1)
