-- Prove2me | solution 1 for LefebvreLemmas.alg_int_poly_four_fives_never_eight
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:42:17.400859+00:00
-- url     : https://prove2.me/submissions/3107d990-07fe-4d66-a12c-8c8f4d3e99c3

import Mathlib

set_option autoImplicit false

private lemma step (q : Polynomial ℤ) (r : ℤ) (hr : q.eval r = 0) :
    ∃ q' : Polynomial ℤ, q = (Polynomial.X - Polynomial.C r) * q' ∧
      ∀ s, s ≠ r → q.eval s = 0 → q'.eval s = 0 := by
  obtain ⟨q', hq'⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  refine ⟨q', hq', fun s hs hqs => ?_⟩
  have e : (s - r) * q'.eval s = 0 := by
    rw [← hqs, hq', Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hs)

private lemma div3 (u : ℤ) (h : u ∣ 3) : u = 1 ∨ u = -1 ∨ u = 3 ∨ u = -3 := by
  have h1 : u.natAbs ∣ 3 := Int.natAbs_dvd_natAbs.mpr h
  have h2 : u.natAbs ≤ 3 := Nat.le_of_dvd (by norm_num) h1
  have h3 := Int.natAbs_eq u
  interval_cases hu : u.natAbs <;> omega

theorem solution (p : Polynomial ℤ) (a b c d : ℤ) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : p.eval a = 5) (hb : p.eval b = 5)
    (hc : p.eval c = 5) (hd : p.eval d = 5) (k : ℤ) : p.eval k ≠ 8 := by
  intro hk
  have z : ∀ s, p.eval s = 5 → (p - Polynomial.C 5).eval s = 0 := fun s hs => by simp [hs]
  obtain ⟨q1, e1, s1⟩ := step (p - Polynomial.C 5) a (z a ha)
  obtain ⟨q2, e2, s2⟩ := step q1 b (s1 b hab.symm (z b hb))
  obtain ⟨q3, e3, s3⟩ := step q2 c (s2 c hbc.symm (s1 c hac.symm (z c hc)))
  obtain ⟨q4, e4, -⟩ := step q3 d (s3 d hcd.symm (s2 d hbd.symm (s1 d had.symm (z d hd))))
  have hk' := congrArg (Polynomial.eval k) e1
  rw [e2, e3, e4] at hk'
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
    hk] at hk'
  have H : (k - a) * ((k - b) * ((k - c) * ((k - d) * q4.eval k))) = 3 := by
    rw [← hk']; norm_num
  have da : k - a ∣ 3 := Dvd.intro _ H
  have db : k - b ∣ 3 := ⟨(k - a) * ((k - c) * ((k - d) * q4.eval k)), by rw [← H]; ring⟩
  have dc : k - c ∣ 3 := ⟨(k - a) * ((k - b) * ((k - d) * q4.eval k)), by rw [← H]; ring⟩
  have dd : k - d ∣ 3 := ⟨(k - a) * ((k - b) * ((k - c) * q4.eval k)), by rw [← H]; ring⟩
  have n1 : k - a ≠ k - b := by omega
  have n2 : k - a ≠ k - c := by omega
  have n3 : k - a ≠ k - d := by omega
  have n4 : k - b ≠ k - c := by omega
  have n5 : k - b ≠ k - d := by omega
  have n6 : k - c ≠ k - d := by omega
  generalize q4.eval k = q at H
  generalize k - a = u at H da n1 n2 n3
  generalize k - b = v at H db n1 n4 n5
  generalize k - c = w at H dc n2 n4 n6
  generalize k - d = x at H dd n3 n5 n6
  rcases div3 u da with rfl | rfl | rfl | rfl <;> rcases div3 v db with rfl | rfl | rfl | rfl <;>
    rcases div3 w dc with rfl | rfl | rfl | rfl <;> rcases div3 x dd with rfl | rfl | rfl | rfl <;>
    omega
