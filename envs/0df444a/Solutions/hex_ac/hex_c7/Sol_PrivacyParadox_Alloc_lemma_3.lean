-- Prove2me | solution 1 for PrivacyParadox.Alloc.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-17T12:57:57.479301+00:00
-- url     : https://prove2.me/submissions/272e15af-f26c-4a80-9890-36b4606be1ac

import Mathlib
import Definitions.hex_5a.hex_31.Def_PrivacyParadox_Alloc_Model

open PrivacyParadox PrivacyParadox.Alloc

/-! Outline for `PrivacyParadox.Alloc.lemma_3` (minimizing player's half of (39)).
The four steps are the holes; `solution` combines them. -/

namespace P2MHole01_122e2fea
theorem solution (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (hp0 : ∀ k ∈ Finset.Icc (1 : ℕ) P.K, p k = (0 : ℝ))
  (A : ℕ → ℝ) : P.U A p = ((1 : ℝ) - P.gam) * ((1 : ℝ) - P.theta) := by
  dsimp only [Prog.U]
  have hS : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k = 0 := by
    rw [Finset.sum_congr rfl (fun k hk => by rw [hp0 k hk])]
    simp
  have hT : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k / A k = 0 := by
    rw [Finset.sum_congr rfl (fun k hk => by rw [hp0 k hk, mul_zero, zero_div])]
    simp
  rw [hT, hS]
  ring
end P2MHole01_122e2fea

/-- Part 1: when every `p k = 0` on the grid, the objective is the constant
`(1 - γ)(1 - θ̄*)`, independent of the allocation `A`. -/
theorem zero_p_U (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (hp0 : ∀ k ∈ Finset.Icc 1 P.K, p k = 0) (A : ℕ → ℝ) :
    P.U A p = (1 - P.gam) * (1 - P.theta) := by
  (first | exact P2MHole01_122e2fea.solution P hP p hp0 A | (apply P2MHole01_122e2fea.solution <;> assumption))

namespace P2MHole02_5ce67a67
theorem solution (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (hlam : (0 : ℝ) < lam) (k : ℕ)
  (hkp : (0 : ℝ) < p k) (hk : k ∈ Finset.Icc (1 : ℕ) P.K) : (0 : ℝ) < P.clipA p lam k := by
  rcases hP with ⟨_, hprphi, _, _, htheta, _, hgam, _, hs, _⟩
  have hphi : (0 : ℝ) < P.phi k := (hprphi k hk).2
  have hsR : (0 : ℝ) < P.s := by exact_mod_cast hs
  have hnum : (0 : ℝ) < P.gam * p k := mul_pos hgam hkp
  have hden : (0 : ℝ) < P.s * P.theta ^ 2 * lam * P.phi k := by positivity
  have hy : (0 : ℝ) < P.gam * p k / (P.s * P.theta ^ 2 * lam * P.phi k) := div_pos hnum hden
  have hsqrt : (0 : ℝ) < Real.sqrt (P.gam * p k / (P.s * P.theta ^ 2 * lam * P.phi k)) := Real.sqrt_pos.mpr hy
  have hdef : P.clipA p lam k = min 1 (Real.sqrt (P.gam * p k / (P.s * P.theta ^ 2 * lam * P.phi k))) := rfl
  rw [hdef, lt_min_iff]
  exact ⟨zero_lt_one, hsqrt⟩
end P2MHole02_5ce67a67

/-- Positivity of the clipped allocation: with `0 < p k` and `0 < lam`
and the standing assumptions (in particular `φ_k > 0`, `γ > 0`, `θ̄* > 0`, `s > 0`),
every `P.clipA p lam k` on the grid is strictly positive. -/
theorem clipA_pos (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (hlam : 0 < lam) (k : ℕ)
    (hkp : 0 < p k) (hk : k ∈ Finset.Icc 1 P.K) : 0 < P.clipA p lam k := by
  (first | exact P2MHole02_5ce67a67.solution P hP p lam hlam k hkp hk | (apply P2MHole02_5ce67a67.solution <;> assumption))

namespace P2MHole03_5b619eb5
/-- `x/A − x/C` decomposes into the target summand plus a non-negative remainder. -/
lemma p2m_term_decomp (x A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    x / A - x / C = x * (C - A) / C ^ 2 + x * (C - A) ^ 2 / (A * C ^ 2) := by
  field_simp [hA, hC]
  ring

/-- Standing gives the positivity of θ, γ, s and of every weight `P.pr k`. -/
lemma p2m_standing_pos (P : Prog) (hP : P.Standing) :
    0 < P.theta ∧ 0 < P.gam ∧ 0 < P.s ∧ (∀ k ∈ Finset.Icc (1 : ℕ) P.K, 0 < P.pr k) := by
  obtain ⟨_, hprphi, _, _, hth, _, hgam, _, hs, _⟩ := hP
  exact ⟨hth, hgam, hs, fun k hk => (hprphi k hk).1⟩

/-- For each `k`, the extra summand is non-negative. -/
lemma p2m_extra_nonneg (P : Prog) (p : ℕ → ℝ) (A C : ℕ → ℝ) (k : ℕ)
    (hk : k ∈ Finset.Icc (1 : ℕ) P.K) (hP : P.Standing)
    (hApos : 0 < A k) (hposp : 0 ≤ p k) (hCpos : 0 < C k) :
    0 ≤ P.pr k * p k * (C k - A k) ^ 2 / (A k * C k ^ 2) := by
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (le_of_lt ((p2m_standing_pos P hP).2.2.2 k hk)) hposp) (sq_nonneg (C k - A k))
  · exact le_of_lt (mul_pos hApos (pow_pos hCpos 2))

theorem solution (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (A : ℕ → ℝ)
  (hApos : ∀ k ∈ Finset.Icc (1 : ℕ) P.K, (0 : ℝ) < A k) (hposp : ∀ k ∈ Finset.Icc (1 : ℕ) P.K, (0 : ℝ) ≤ p k)
  (hapos : ∀ k ∈ Finset.Icc (1 : ℕ) P.K, (0 : ℝ) < P.clipA p lam k) :
  P.U A p - P.U (P.clipA p lam) p ≥
    P.gam / (↑P.s * P.theta ^ (2 : ℕ)) *
      ∑ k ∈ Finset.Icc (1 : ℕ) P.K, P.pr k * p k * (P.clipA p lam k - A k) / P.clipA p lam k ^ (2 : ℕ) := by
  let C : ℕ → ℝ := P.clipA p lam
  let s : Finset ℕ := Finset.Icc (1 : ℕ) P.K
  have hU : P.U A p - P.U C p =
      P.gam / (↑P.s * P.theta ^ 2) * (∑ k ∈ s, P.pr k * p k / A k - ∑ k ∈ s, P.pr k * p k / C k) := by
    unfold Prog.U
    ring
  have hterm (k : ℕ) (hk : k ∈ s) :
      P.pr k * p k / A k - P.pr k * p k / C k =
        P.pr k * p k * (C k - A k) / C k ^ 2 + P.pr k * p k * (C k - A k) ^ 2 / (A k * C k ^ 2) :=
    p2m_term_decomp (P.pr k * p k) (A k) (C k) (hApos k hk) (hapos k hk)
  have hsum : (∑ k ∈ s, P.pr k * p k / A k - ∑ k ∈ s, P.pr k * p k / C k) =
      (∑ k ∈ s, P.pr k * p k * (C k - A k) / C k ^ 2) + (∑ k ∈ s, P.pr k * p k * (C k - A k) ^ 2 / (A k * C k ^ 2)) := by
    calc
      ∑ k ∈ s, P.pr k * p k / A k - ∑ k ∈ s, P.pr k * p k / C k
        = ∑ k ∈ s, (P.pr k * p k / A k - P.pr k * p k / C k) := by rw [←Finset.sum_sub_distrib]
      _ = ∑ k ∈ s, (P.pr k * p k * (C k - A k) / C k ^ 2 + P.pr k * p k * (C k - A k) ^ 2 / (A k * C k ^ 2)) :=
        Finset.sum_congr rfl fun k hk => hterm k hk
      _ = (∑ k ∈ s, P.pr k * p k * (C k - A k) / C k ^ 2) + (∑ k ∈ s, P.pr k * p k * (C k - A k) ^ 2 / (A k * C k ^ 2)) :=
        Finset.sum_add_distrib
  have hc : 0 < P.gam / (↑P.s * P.theta ^ 2) := by
    apply div_pos (p2m_standing_pos P hP).2.1
    exact mul_pos (Nat.cast_pos.mpr (p2m_standing_pos P hP).2.2.1) (pow_pos (p2m_standing_pos P hP).1 2)
  have hextra : 0 ≤ ∑ k ∈ s, P.pr k * p k * (C k - A k) ^ 2 / (A k * C k ^ 2) :=
    Finset.sum_nonneg fun k hk => p2m_extra_nonneg P p A C k hk hP (hApos k hk) (hposp k hk) (hapos k hk)
  calc
    P.U A p - P.U (P.clipA p lam) p
      = P.U A p - P.U C p := rfl
    _ = P.gam / (↑P.s * P.theta ^ 2) * (∑ k ∈ s, P.pr k * p k / A k - ∑ k ∈ s, P.pr k * p k / C k) := by rw [hU]
    _ = P.gam / (↑P.s * P.theta ^ 2) *
        ((∑ k ∈ s, P.pr k * p k * (C k - A k) / C k ^ 2) + (∑ k ∈ s, P.pr k * p k * (C k - A k) ^ 2 / (A k * C k ^ 2))) := by rw [hsum]
    _ ≥ P.gam / (↑P.s * P.theta ^ 2) * (∑ k ∈ s, P.pr k * p k * (C k - A k) / C k ^ 2) := by
      rw [mul_add]
      nlinarith [mul_nonneg (le_of_lt hc) hextra]
    _ = P.gam / (↑P.s * P.theta ^ (2 : ℕ)) *
        ∑ k ∈ s, P.pr k * p k * (C k - A k) / C k ^ 2 := by
      ring_nf
    _ = P.gam / (↑P.s * P.theta ^ (2 : ℕ)) *
        ∑ k ∈ s, P.pr k * p k * (P.clipA p lam k - A k) / P.clipA p lam k ^ (2 : ℕ) := by
      simp [C, s]
end P2MHole03_5b619eb5

/-- KKT first-order step: for any `A` with `A k > 0` on the grid, `p` non-negative on the
grid, and `A* = P.clipA p lam` with `A* k > 0` on the grid,
`U(A,p) - U(A*,p)` is at least the convexity (tangent-line) gap
`(γ/(s θ̄*²)) · Σ_k π_k p_k (A*_k - A_k)/(A*_k)²`. -/
-- riskiest
theorem u_tangent (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (A : ℕ → ℝ)
    (hApos : ∀ k ∈ Finset.Icc 1 P.K, 0 < A k)
    (hposp : ∀ k ∈ Finset.Icc 1 P.K, 0 ≤ p k)
    (hapos : ∀ k ∈ Finset.Icc 1 P.K, 0 < P.clipA p lam k) :
    P.U A p - P.U (P.clipA p lam) p ≥
      P.gam / (P.s * P.theta ^ 2) *
        ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k * (P.clipA p lam k - A k) / (P.clipA p lam k) ^ 2 := by
  (first | exact P2MHole03_5b619eb5.solution P hP p lam A hApos hposp hapos | (apply P2MHole03_5b619eb5.solution <;> assumption))

namespace P2MHole04_3b8eccf2
open Classical

/-- Unclipped cell: `clipA < 1` means `clipA = sqrt(gam·p/(sθ²λφ))` with `clipA² = gam·p/(sθ²λφ)`,
so the per-cell coefficient of the LHS equals the Lagrange term exactly. -/
theorem unclipped_eq (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (hlam : (0 : ℝ) < lam)
    (hp : ∀ k ∈ Finset.Icc (1 : ℕ) P.K, (0 : ℝ) < p k ∧ p k ≤ (1 : ℝ))
    (k : ℕ) (hk : k ∈ Finset.Icc (1 : ℕ) P.K) (halt : P.clipA p lam k < (1 : ℝ)) :
    P.gam / (↑P.s * P.theta ^ (2 : ℕ)) * P.pr k * p k / P.clipA p lam k ^ (2 : ℕ) =
      lam * P.pr k * P.phi k := by
  obtain ⟨hK, hprphi, hmono, hsum, htheta, htheta1, hgam, hgam1, hs, hbl⟩ := hP
  set D : ℝ := P.gam * p k / (↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k) with hD
  have hpk : (0 : ℝ) < p k := (hp k hk).1
  have hphi : (0 : ℝ) < P.phi k := (hprphi k hk).2
  have hsR : (0 : ℝ) < ↑P.s := Nat.cast_pos.mpr hs
  have hDpos : (0 : ℝ) < D := by positivity
  have hclip : P.clipA p lam k = min 1 (Real.sqrt D) := by
    simpa [hD] using
      (show P.clipA p lam k = min 1 (Real.sqrt (P.gam * p k / (↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k))) by rfl)
  have hsq : Real.sqrt D < 1 := by
    rw [hclip] at halt
    exact (min_lt_iff.mp halt).resolve_left (by norm_num)
  have hak : P.clipA p lam k = Real.sqrt D := by rw [hclip, min_eq_right (le_of_lt hsq)]
  have hak2 : P.clipA p lam k ^ (2 : ℕ) = D := by rw [hak, Real.sq_sqrt (le_of_lt hDpos)]
  have hden : (0 : ℝ) < ↑P.s * P.theta ^ (2 : ℕ) := by positivity
  rw [hak2, hD]
  field_simp [hden.ne', hDpos.ne', hpk.ne', hgam.ne', htheta.ne', hsR.ne', hlam.ne', hphi.ne']

/-- Clipped cell: `clipA ≥ 1` means `clipA = 1` and `gam·p ≥ sθ²λφ`, so the per-cell coefficient of
the LHS is at least the Lagrange term. -/
theorem clipped_ge (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (hlam : (0 : ℝ) < lam)
    (hp : ∀ k ∈ Finset.Icc (1 : ℕ) P.K, (0 : ℝ) < p k ∧ p k ≤ (1 : ℝ))
    (k : ℕ) (hk : k ∈ Finset.Icc (1 : ℕ) P.K) (hge : (1 : ℝ) ≤ P.clipA p lam k) :
    P.gam / (↑P.s * P.theta ^ (2 : ℕ)) * P.pr k * p k / P.clipA p lam k ^ (2 : ℕ) ≥
      lam * P.pr k * P.phi k := by
  obtain ⟨hK, hprphi, hmono, hsum, htheta, htheta1, hgam, hgam1, hs, hbl⟩ := hP
  set D : ℝ := P.gam * p k / (↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k) with hD
  have hpk : (0 : ℝ) < p k := (hp k hk).1
  have hphi : (0 : ℝ) < P.phi k := (hprphi k hk).2
  have hsR : (0 : ℝ) < ↑P.s := Nat.cast_pos.mpr hs
  have hDpos : (0 : ℝ) < D := by positivity
  have hclip : P.clipA p lam k = min 1 (Real.sqrt D) := by
    simpa [hD] using
      (show P.clipA p lam k = min 1 (Real.sqrt (P.gam * p k / (↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k))) by rfl)
  have hsq : (1 : ℝ) ≤ Real.sqrt D := by simpa [hclip] using hge
  have hak1 : P.clipA p lam k = 1 := by rw [hclip, min_eq_left hsq]
  have hD1 : (1 : ℝ) ≤ D := (Real.sqrt_le_sqrt_iff (le_of_lt hDpos)).mp (by simpa using hsq)
  have hden2 : (0 : ℝ) < ↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k := by positivity
  have hD1' : (1 : ℝ) ≤ P.gam * p k / (↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k) := by
    simpa [hD] using hD1
  have hcore : ↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k ≤ P.gam * p k :=
    (one_le_div hden2).mp hD1'
  have hpr : (0 : ℝ) < P.pr k := (hprphi k hk).1
  have hden : (0 : ℝ) < ↑P.s * P.theta ^ (2 : ℕ) := by positivity
  rw [hak1, one_pow, div_one]
  field_simp [hden.ne']
  simpa [mul_assoc, mul_comm, mul_left_comm] using hcore

theorem solution (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (hlam : (0 : ℝ) < lam)
  (hb : ∑ k ∈ Finset.Icc (1 : ℕ) P.K, P.pr k * P.phi k * P.clipA p lam k + P.l = P.B / ↑P.s)
  (hp : ∀ k ∈ Finset.Icc (1 : ℕ) P.K, (0 : ℝ) < p k ∧ p k ≤ (1 : ℝ)) (A : ℕ → ℝ) (hA : P.FeasA A) :
  P.gam / (↑P.s * P.theta ^ (2 : ℕ)) *
      ∑ k ∈ Finset.Icc (1 : ℕ) P.K, P.pr k * p k * (P.clipA p lam k - A k) / P.clipA p lam k ^ (2 : ℕ) ≥
    (0 : ℝ) := by
  obtain ⟨hK, hprphi, hmono, hsum, htheta, htheta1, hgam, hgam1, hs, hbl⟩ := hP
  have hP : P.Standing := ⟨hK, hprphi, hmono, hsum, htheta, htheta1, hgam, hgam1, hs, hbl⟩
  set ak : ℕ → ℝ := fun k => P.clipA p lam k with hak_def
  set arg : ℕ → ℝ := fun k => P.gam * p k / (↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k) with harg_def
  set chk : ℕ → ℝ := fun k => P.gam / (↑P.s * P.theta ^ (2 : ℕ)) * P.pr k * p k / ak k ^ (2 : ℕ) with hchk_def
  have hsR : (0 : ℝ) < ↑P.s := Nat.cast_pos.mpr hs
  -- target LHS equals sum of chk_k * (ak_k - A_k)
  have hlhs : P.gam / (↑P.s * P.theta ^ (2 : ℕ)) *
      ∑ k ∈ Finset.Icc (1 : ℕ) P.K, P.pr k * p k * (P.clipA p lam k - A k) / P.clipA p lam k ^ (2 : ℕ) =
      ∑ k ∈ Finset.Icc (1 : ℕ) P.K, chk k * (ak k - A k) := by
    have hsum0 : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k * (P.clipA p lam k - A k) / P.clipA p lam k ^ (2 : ℕ) =
        ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k * (ak k - A k) / ak k ^ (2 : ℕ) := by
      apply Finset.sum_congr rfl
      intro k hk
      rfl
    rw [hsum0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    simp [hchk_def]
    ring
  -- budget facts
  have hbA : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * ak k = P.B / ↑P.s - P.l := by
    have h1 : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * ak k + P.l = P.B / ↑P.s := by
      simpa [hak_def] using hb
    linarith
  have hAb : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * A k ≤ P.B / ↑P.s - P.l := by
    linarith [hA.2]
  have hbudget : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * (ak k - A k) := by
    have h1 : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * (ak k - A k) =
        ∑ k ∈ Finset.Icc 1 P.K, (P.pr k * P.phi k * ak k - P.pr k * P.phi k * A k) := by
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [h1, Finset.sum_sub_distrib, hbA]
    linarith [hAb]
  have htermA : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 P.K, lam * P.pr k * P.phi k * (ak k - A k) := by
    have h1 : ∑ k ∈ Finset.Icc 1 P.K, lam * P.pr k * P.phi k * (ak k - A k) =
        lam * ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * (ak k - A k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [h1]
    exact mul_nonneg (le_of_lt hlam) hbudget
  -- per-k decomposition
  have hcase (k : ℕ) (hk : k ∈ Finset.Icc 1 P.K) :
      chk k * (ak k - A k) =
        lam * P.pr k * P.phi k * (ak k - A k) + (chk k - lam * P.pr k * P.phi k) * (ak k - A k) := by
    ring
  have hnonneg (k : ℕ) (hk : k ∈ Finset.Icc 1 P.K) :
      (0 : ℝ) ≤ (chk k - lam * P.pr k * P.phi k) * (ak k - A k) := by
    by_cases halt : ak k < 1
    · -- unclipped: chk = lam·π·φ exactly, product = 0
      have heq : P.gam / (↑P.s * P.theta ^ (2 : ℕ)) * P.pr k * p k / P.clipA p lam k ^ (2 : ℕ) =
          lam * P.pr k * P.phi k := unclipped_eq P hP p lam hlam hp k hk (by simpa [hak_def] using halt)
      have heq' : chk k = lam * P.pr k * P.phi k := by simpa [hchk_def, hak_def] using heq
      rw [heq']
      ring_nf
      norm_num
    · -- clipped: ak = 1, coefficient ≥ lagrange term, and 1 - A ≥ 0
      have hge : (1 : ℝ) ≤ ak k := not_lt.mp halt
      have hak1 : ak k = 1 :=
        le_antisymm (by
          rw [hak_def]
          exact min_le_left (1 : ℝ) (Real.sqrt (P.gam * p k / (↑P.s * P.theta ^ (2 : ℕ) * lam * P.phi k)))) hge
      have hmu : chk k ≥ lam * P.pr k * P.phi k := by
        simpa [hchk_def, hak_def] using clipped_ge P hP p lam hlam hp k hk (by simpa [hak_def] using hge)
      have hmu0 : (0 : ℝ) ≤ chk k - lam * P.pr k * P.phi k := sub_nonneg.mpr hmu
      have hdiff : (0 : ℝ) ≤ ak k - A k := by
        rw [hak1]
        exact sub_nonneg.mpr (hA.1 k hk).2
      exact mul_nonneg hmu0 hdiff
  have htermB : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 P.K, (chk k - lam * P.pr k * P.phi k) * (ak k - A k) := by
    exact Finset.sum_nonneg (fun k hk => hnonneg k hk)
  have hdecomp : ∑ k ∈ Finset.Icc 1 P.K, chk k * (ak k - A k) =
      ∑ k ∈ Finset.Icc 1 P.K, lam * P.pr k * P.phi k * (ak k - A k) +
      ∑ k ∈ Finset.Icc 1 P.K, (chk k - lam * P.pr k * P.phi k) * (ak k - A k) := by
    rw [Finset.sum_congr rfl (fun k hk => hcase k hk), Finset.sum_add_distrib]
  have hsum : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 P.K, chk k * (ak k - A k) := by
    rw [hdecomp]
    linarith [htermA, htermB]
  rw [hlhs]
  exact hsum
end P2MHole04_3b8eccf2

/-- Budget + upper-bound step: under the Part-2 assumptions and for feasible `A`,
the convexity gap `(γ/(s θ̄*²)) · Σ_k π_k p_k (A*_k - A_k)/(A*_k)²` is non-negative.
(Interior coordinates: KKT identity `γ p_k/(A*_k)² = λ* s θ̄*² φ_k` and the budget;
upper-bound coordinates `A*_k = 1`: the summand is `γ π_k p_k (1 - A_k) ≥ 0`.) -/
theorem u_gap_nonneg (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hb : ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * P.clipA p lam k + P.l = P.B / P.s)
    (hp : ∀ k ∈ Finset.Icc 1 P.K, 0 < p k ∧ p k ≤ 1) (A : ℕ → ℝ) (hA : P.FeasA A) :
    P.gam / (P.s * P.theta ^ 2) *
      ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k * (P.clipA p lam k - A k) / (P.clipA p lam k) ^ 2 ≥ 0 := by
  (first | exact P2MHole04_3b8eccf2.solution P hP p lam hlam hb hp A hA | (apply P2MHole04_3b8eccf2.solution <;> assumption))

theorem solution (P : Prog) (hP : P.Standing) (p : ℕ → ℝ) :
    ((∀ k ∈ Finset.Icc 1 P.K, p k = 0) →
        ∀ A : ℕ → ℝ, P.FeasA A → ∀ A' : ℕ → ℝ, P.FeasA A' → P.U A p ≤ P.U A' p) ∧
      ((∀ k ∈ Finset.Icc 1 P.K, 0 < p k ∧ p k ≤ 1) → ∀ lam : ℝ, 0 < lam →
        ∑ k ∈ Finset.Icc 1 P.K, P.pr k * P.phi k * P.clipA p lam k + P.l = P.B / P.s →
        P.FeasA (P.clipA p lam) ∧
          ∀ A : ℕ → ℝ, P.FeasA A → P.U (P.clipA p lam) p ≤ P.U A p) := by
  refine ⟨?_, ?_⟩
  · intro hp0 A hA A' hA'
    have h1 : P.U A p = (1 - P.gam) * (1 - P.theta) := zero_p_U P hP p hp0 A
    have h2 : P.U A' p = (1 - P.gam) * (1 - P.theta) := zero_p_U P hP p hp0 A'
    linarith
  · intro hp lam hlam hb
    have hpos : ∀ k ∈ Finset.Icc 1 P.K, 0 < P.clipA p lam k :=
      fun k hk => clipA_pos P hP p lam hlam k (hp k hk).1 hk
    have hle : ∀ k ∈ Finset.Icc 1 P.K, P.clipA p lam k ≤ 1 :=
      fun k hk => min_le_left _ _
    have hfeas : P.FeasA (P.clipA p lam) :=
      ⟨fun k hk => ⟨hpos k hk, hle k hk⟩, le_of_eq hb⟩
    refine ⟨hfeas, ?_⟩
    intro A hA
    have hApos : ∀ k ∈ Finset.Icc 1 P.K, 0 < A k := fun k hk => (hA.1 k hk).1
    have hposp : ∀ k ∈ Finset.Icc 1 P.K, 0 ≤ p k := fun k hk => le_of_lt (hp k hk).1
    have ht : P.U A p - P.U (P.clipA p lam) p ≥
        P.gam / (P.s * P.theta ^ 2) *
          ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k * (P.clipA p lam k - A k) / (P.clipA p lam k) ^ 2 :=
      u_tangent P hP p lam A hApos hposp hpos
    have hg : P.gam / (P.s * P.theta ^ 2) *
        ∑ k ∈ Finset.Icc 1 P.K, P.pr k * p k * (P.clipA p lam k - A k) / (P.clipA p lam k) ^ 2 ≥ 0 :=
      u_gap_nonneg P hP p lam hlam hb hp A hA
    exact sub_nonneg.mp (le_trans hg ht)
