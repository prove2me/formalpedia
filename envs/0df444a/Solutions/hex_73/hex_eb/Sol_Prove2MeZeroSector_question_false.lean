-- Prove2me | solution 1 for Prove2MeZeroSector.question_false
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T04:30:47.63062+00:00
-- url     : https://prove2.me/submissions/87a49130-4be7-49cb-8d3e-9be71199013c

import Definitions.hex_5d.hex_a5.Def_Prove2MeZeroSector

open Prove2MeZeroSector Polynomial

private lemma real_discr (P : Cubic ℝ) (ha : P.a ≠ 0)
    (hr : ∀ z : ℂ, (P.toPoly.map Complex.ofRealHom).IsRoot z → z.im = 0) :
    0 ≤ P.discr := by
  obtain ⟨x, y, z, h⟩ := (Cubic.splits_iff_roots_eq_three (φ := Complex.ofRealHom) ha).mp
    (IsAlgClosed.splits _)
  have real_root (w : ℂ) (hw : w ∈ ({x, y, z} : Multiset ℂ)) : (w.re : ℂ) = w := by
    rw [← h, Cubic.map_roots, mem_roots (Polynomial.map_ne_zero (Cubic.ne_zero_of_a_ne_zero ha))] at hw
    simpa [hr w hw] using Complex.re_add_im w
  have hD := Cubic.discr_eq_prod_three_roots ha h
  change (P.discr : ℂ) = ((P.a : ℂ) * P.a * (x-y) * (x-z) * (y-z)) ^ 2 at hD
  have heq : P.discr = (P.a * P.a * (x.re-y.re) * (x.re-z.re) * (y.re-z.re)) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    rw [real_root x (by simp), real_root y (by simp), real_root z (by simp)]
    exact hD
  rw [heq]
  exact sq_nonneg _

private lemma transform (q : ℝ) (hq : 0 < q) :
    diagonal (-Real.log q) 3 ((X - 1) ^ 3) =
      (Cubic.toPoly ⟨q^27, -3*q^8, 3*q, -1⟩) := by
  let F (k : ℕ) (a : ℝ) := monomial k (a * Real.exp (- -Real.log q * (k : ℝ) ^ (3 : ℝ)))
  have hz (k : ℕ) : F k 0 = 0 := by simp [F]
  have hadd (k : ℕ) (a b : ℝ) : F k (a + b) = F k a + F k b := by simp [F, add_mul]
  have term (n : ℕ) (a : ℝ) : ((monomial n) a).sum F = monomial n (a * q^(n^3)) := by
    rw [sum_monomial_index _ _ (hz n)]
    have hw : Real.exp (- -Real.log q * (n : ℝ) ^ (3 : ℝ)) = q ^ (n^3) := by
      rw [neg_neg, Real.rpow_ofNat, mul_comm, ← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hq]
    simp only [F, hw]
  have hpoly : (X - 1 : ℝ[X]) ^ 3 =
      monomial 3 1 + monomial 2 (-3) + monomial 1 3 + monomial 0 (-1) := by
    simp only [← C_mul_X_pow_eq_monomial, map_neg, map_ofNat, map_one]
    ring
  change ((X - 1 : ℝ[X]) ^ 3).sum F = _
  rw [hpoly, sum_add_index _ _ _ hz hadd, sum_add_index _ _ _ hz hadd,
    sum_add_index _ _ _ hz hadd, term, term, term, term]
  norm_num [Cubic.toPoly, ← C_mul_X_pow_eq_monomial]

theorem solution : ¬ ∀ α p : ℝ, 0 < α → 0 < p → (reduces (diagonal α p) ↔ 2 ≤ p) := by
  intro h
  let q : ℝ := 99/100
  let P : Cubic ℝ := ⟨q^27, -3*q^8, 3*q, -1⟩
  have hq : 0 < q := by norm_num [q]
  have hred := (h (-Real.log q) 3 (neg_pos.mpr (Real.log_neg hq (by norm_num [q])))
    (by norm_num)).mpr (by norm_num)
  have hD : P.discr < 0 := by norm_num [P, Cubic.discr, q]
  apply hD.not_ge
  apply real_discr P (pow_ne_zero 27 hq.ne')
  intro z hz
  by_contra him
  have harg : z.arg ≠ 0 := fun he => him (Complex.arg_eq_zero_iff.mp he).2
  let θ := min |z.arg| (Real.pi / 4)
  have hθ : 0 < θ := lt_min (abs_pos.mpr harg) (by positivity)
  obtain ⟨γ, _, hγ, hall⟩ := hred θ hθ
    (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
  have hin : rootsIn θ ((X - 1) ^ 3) := by
    intro w hw
    have hw1 : w = 1 := by simpa [Polynomial.IsRoot, sub_eq_zero] using hw
    right
    simpa [hw1] using hθ.le
  have hout := hall _ hin
  rw [transform q hq] at hout
  rcases hout z hz with hzero | hle
  · exact him (by simp [hzero])
  · exact (hγ.trans_le (min_le_left _ _)).not_ge hle
