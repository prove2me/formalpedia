-- Prove2me | solution 1 for SuperBAE.Restriction.eq_4_3_trivial
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-02T01:13:48.563296+00:00
-- url     : https://prove2.me/submissions/03b27b5c-f2de-4d02-9fc0-96942709d7c5

import Mathlib
import Definitions.hex_f7.hex_e2.Def_SuperBAE_Restriction_Model

open SuperBAE SuperBAE.Restriction

-- A1: σ_k σ_{k+1} = -1, i.e. the two grading signs are opposite.
lemma sgn_opp (odd : ℕ → Bool) (k : ℕ) (hA1 : odd k ≠ odd (k + 1)) :
    sgn odd (k + 1) = -sgn odd k := by
  cases h1 : odd k <;> cases h2 : odd (k + 1) <;> (try simp [h1, h2] at hA1) <;> simp [sgn, h1, h2]

lemma sgn_prod_one (odd : ℕ → Bool) (k : ℕ) (hA1 : odd k ≠ odd (k + 1)) :
    -(sgn odd k * sgn odd (k + 1)) = 1 := by
  cases h1 : odd k <;> cases h2 : odd (k + 1) <;> (try simp [h1, h2] at hA1) <;> simp [sgn, h1, h2]

namespace P2MHole01_2b083d2a
theorem solution (L : ℕ) (odd : ℕ → Bool) (d k : ℕ) (u : ℂ) (hk : (2 : ℕ) ≤ k) (hd : k + (2 : ℕ) ≤ d) :
  lam L odd d k u = lam L odd d (k + (1 : ℕ)) u := by
  dsimp only [lam]
  split_ifs <;> (try omega) <;> rfl
end P2MHole01_2b083d2a

-- Both types lie strictly inside 1..d, so lam uses its interior branch for both.
lemma lam_inner_eq (L : ℕ) (odd : ℕ → Bool) (d k : ℕ) (u : ℂ)
    (hk : 2 ≤ k) (hd : k + 2 ≤ d) : lam L odd d k u = lam L odd d (k + 1) u := by
  (first | exact P2MHole01_2b083d2a.solution L odd d k u hk hd | (apply P2MHole01_2b083d2a.solution <;> assumption))

namespace P2MHole02_c8174eda
theorem solution : ∀ (d : ℕ) (roots : ℕ → Finset ℂ) (k : ℕ),
  roots (k - (1 : ℕ)) = roots (k + (1 : ℕ)) →
    (2 : ℕ) ≤ k → k + (2 : ℕ) ≤ d → ∀ (v : ℂ), Q d roots (k - (1 : ℕ)) v = Q d roots (k + (1 : ℕ)) v := by
  intro d roots k hEq hk2 hkp2 v
  have h1 : 1 ≤ k - 1 := by omega
  have h2 : k - 1 ≤ d - 1 := by omega
  have h3 : 1 ≤ k + 1 := by omega
  have h4 : k + 1 ≤ d - 1 := by omega
  unfold Q
  simp [h1, h2, h3, h4]
  rw [hEq]
end P2MHole02_c8174eda

-- riskiest
-- R1 identifies the two root families and both types lie in 1..d-1, so the
-- Q-polynomials are literally equal.
lemma Q_same_type (d : ℕ) (roots : ℕ → Finset ℂ) (k : ℕ)
    (hR1 : roots (k - 1) = roots (k + 1)) (hk : 2 ≤ k) (hd : k + 2 ≤ d) :
    ∀ v : ℂ, Q d roots (k - 1) v = Q d roots (k + 1) v := by
  (first | (apply P2MHole02_c8174eda.solution <;> assumption))

lemma one_ab_over_ba (A B : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    1 = A * B / (B * A) := by
  field_simp [hA, hB]

theorem solution (L : ℕ) (odd : ℕ → Bool) (d : ℕ) (roots : ℕ → Finset ℂ) (k : ℕ)
    (hA1 : odd k ≠ odd (k + 1)) (hA2k : 2 ≤ k) (hA2d : k + 2 ≤ d)
    (hn : numOdd odd d < numEven odd d)
    (hR1 : roots (k - 1) = roots (k + 1)) (hreg : Regular L odd d roots) :
    ∀ u ∈ roots k, eq4_3 d odd roots k u ∧ bae L odd d roots k u := by
  intro u hu
  have hkIcc : k ∈ Finset.Icc 1 (d - 1) := by
    simp [Finset.mem_Icc]
    refine ⟨by omega, (Nat.le_sub_iff_add_le (by omega)).mpr ?_⟩
    omega
  obtain ⟨hL, hL1, hQ1, hQk, hQp⟩ := hreg k hkIcc u hu
  have hsop : sgn odd (k + 1) = -sgn odd k := sgn_opp odd k hA1
  have hcoef : -(sgn odd k * sgn odd (k + 1)) = 1 := sgn_prod_one odd k hA1
  have hlam : lam L odd d k u = lam L odd d (k + 1) u := lam_inner_eq L odd d k u hA2k hA2d
  have hQs : ∀ v, Q d roots (k - 1) v = Q d roots (k + 1) v := Q_same_type d roots k hR1 hA2k hA2d
  have hshift1 : u + sgn odd (k + 1) = u - sgn odd k := by rw [hsop]; ring
  have hshift2 : u - sgn odd (k + 1) = u + sgn odd k := by rw [hsop]; ring
  have hAnz : Q d roots (k - 1) u ≠ 0 := by simpa [hQs u] using hQp
  have hBnz : Q d roots (k - 1) (u + sgn odd k) ≠ 0 := hQ1
  constructor
  · unfold eq4_3
    rw [← hQs (u + sgn odd k), ← hQs u]
    exact one_ab_over_ba (Q d roots (k - 1) u) (Q d roots (k - 1) (u + sgn odd k)) hAnz hBnz
  · unfold bae
    rw [hlam, hcoef, hshift1, hshift2, ← hQs u, ← hQs (u + sgn odd k)]
    field_simp [hL1, hBnz, hQk, hAnz]
