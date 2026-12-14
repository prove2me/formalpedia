-- Prove2me | solution 1 for CharPSComp.leaf_values_prime_power
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:03:29.435887+00:00
-- url     : https://prove2.me/submissions/46007cd0-9350-43b3-8222-272e4ddacb61

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J

open Polynomial

namespace P2M_8f0c0a1b

open Polynomial

theorem trunc_C {R : Type*} [CommRing R] (u : ℕ) (hu : 1 ≤ u) (c : R) :
    CharPSComp.trunc u (C c) = C c := by
  unfold CharPSComp.trunc
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    simp [Polynomial.coeff_C, hi]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

theorem trunc_one {R : Type*} [CommRing R] (F : R[X]) :
    CharPSComp.trunc 1 F = C (F.coeff 0) := by
  unfold CharPSComp.trunc
  simp

theorem strided_const {R : Type*} [CommRing R] (f : R[X]) (m w t : ℕ) (hw : m ≤ w) :
    CharPSComp.strided f m w t = C (if t < m then f.coeff t else 0) := by
  unfold CharPSComp.strided
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0; simp
  rw [Finset.sum_eq_single 0]
  · split_ifs with h1 h2 h2 <;> simp_all
  · intro i _ hi
    have : m ≤ t + w * i := by
      have : w ≤ w * i := Nat.le_mul_of_pos_right w (Nat.pos_of_ne_zero hi)
      omega
    rw [if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr hpos) h

theorem Phi_coeff_zero {R : Type*} [CommRing R] (k : ℕ) (A : R[X]) :
    (CharPSComp.Phi k A).coeff 0 = A.coeff 0 ^ k := by
  unfold CharPSComp.Phi
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single 0]
  · rw [pow_zero, mul_one, Polynomial.coeff_C_zero]
  · intro i _ hi
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (Ne.symm hi)]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

end P2M_8f0c0a1b

open CharPSComp

/-- Leaf values in prime-power characteristic, Zhu, *Faster Power Series Composition in Fixed
Positive Characteristic*, STOC 2027 submission (manuscript sha256 e63e0527…), §3.6.1, "Leaf
values", p.15 (PDF p.16).

Let `R` have characteristic `pᵉ`, `e ≥ 1`, `η = p^{e−1}`, `N = p^{⌈log_p n⌉}`,
`K = p^a = p^{⌈log_p σ⌉}`. In both cases `m ≤ n` and `m > n`, the leaf at index `t` of tree `α` has
value
`J^{(α)}_{K,t} = Σ_{i ≥ 0, α+η(t+Ki) < m} f_{α+η(t+Ki)} (g₀^{ηK})ⁱ` for `0 ≤ α < η`, `0 ≤ t < K`,
a constant polynomial.

**Formalization Note** The sum is `f_{ηK, α+ηt}` evaluated at `g₀^{ηK}`; `J^{(α)}_{w,t}` is
`Jpe N m p η j α t` with `w = pʲ` (`Def_CharPSComp_J`), here at `j = a`. -/
theorem solution {R : Type*} [CommRing R] [Nontrivial R] (p e : ℕ) [Fact p.Prime]
    (he : 1 ≤ e) [CharP R (p ^ e)] (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : R[X])
    (hf : f.degree < m) (hg : g.degree < n) (α t : ℕ) (hα : α < p ^ (e - 1))
    (ht : t < Kpow p m n) :
    Jpe (Npow p n) m p (p ^ (e - 1)) (Nat.clog p (min m n)) α t f g
      = C ((strided f m (p ^ (e - 1) * Kpow p m n) (α + p ^ (e - 1) * t)).eval
          (g.coeff 0 ^ (p ^ (e - 1) * Kpow p m n))) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hKdef : Kpow p m n = p ^ Nat.clog p (min m n) := rfl
  rw [hKdef]
  unfold Jpe
  have hKpos : 0 < p ^ Nat.clog p (min m n) := by positivity
  have hNpos : 0 < Npow p n := by unfold Npow; positivity
  have hKN : p ^ Nat.clog p (min m n) ∣ Npow p n := by
    unfold Npow; exact Nat.pow_dvd_pow p (Nat.clog_mono_right p (min_le_right m n))
  have hKle : p ^ Nat.clog p (min m n) ≤ Npow p n := Nat.le_of_dvd hNpos hKN
  have hdiv : 1 ≤ Npow p n / p ^ Nat.clog p (min m n) := (Nat.one_le_div_iff hKpos).mpr hKle
  by_cases hmn : m ≤ n
  · have hmK : m ≤ p ^ Nat.clog p (min m n) := by
      rw [min_eq_left hmn]; exact Nat.le_pow_clog hp m
    have hη1 : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
    have hw : m ≤ p ^ (e - 1) * p ^ Nat.clog p (min m n) :=
      le_trans hmK (Nat.le_mul_of_pos_left _ hη1)
    rw [P2M_8f0c0a1b.strided_const f m _ _ hw, Polynomial.C_comp,
      P2M_8f0c0a1b.trunc_C _ hdiv, Polynomial.eval_C]
  · have hmin : min m n = n := min_eq_right (by omega)
    have hKN' : p ^ Nat.clog p (min m n) = Npow p n := by rw [hmin]; rfl
    unfold hpow gamma
    rw [hKN', Nat.div_self hNpos, P2M_8f0c0a1b.trunc_one, P2M_8f0c0a1b.trunc_one,
      P2M_8f0c0a1b.trunc_one]
    congr 1
    rw [Polynomial.comp_C, Polynomial.coeff_C_zero, ← Polynomial.C_pow, Polynomial.coeff_C_zero,
      P2M_8f0c0a1b.Phi_coeff_zero, ← pow_mul,
      show Npow p n * p ^ (e - 1) = p ^ (e - 1) * Npow p n from Nat.mul_comm _ _]
