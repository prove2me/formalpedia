-- Prove2me | solution 1 for GlobalTheory.WildChar.fix_of_pow_fix
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:50:34.704989+00:00
-- url     : https://prove2.me/submissions/7149cedc-ea6f-40e2-81dd-15c70b9ba129

import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_bb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterTrivialAtWildOfCoprimePow
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.WildChar
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (p : ℕ)
    (A : ValuationSubring Ω) (hp : A.valuation (p : Ω) < 1)
    (τ : Gal(Ω/F)) (hτ : ∀ y : Ω, y ≠ 0 → A.valuation (τ y / y - 1) < 1)
    (n : ℕ) (hn : Nat.Coprime n p) (y : Ω) (hy : (τ ^ n) y = y) : τ y = y  := by
  by_contra hne
  have hd0 : τ y - y ≠ 0 := sub_ne_zero.2 hne
  have hτ' : ∀ z : Ω, z ≠ 0 → A.valuation (τ z - z) < A.valuation z := by
    intro z hz
    have h1 := hτ z hz
    have hv : 0 < A.valuation z := (Valuation.pos_iff _).2 hz
    have e : τ z - z = (τ z / z - 1) * z := by field_simp
    rw [e, map_mul]
    calc A.valuation (τ z / z - 1) * A.valuation z < 1 * A.valuation z := mul_lt_mul_of_pos_right h1 hv
      _ = A.valuation z := one_mul _
  have hpow : ∀ w : Ω, w ≠ 0 → ∀ i : ℕ, A.valuation ((τ ^ i) w - w) < A.valuation w := by
    intro w hw i
    induction i with
    | zero =>
      rw [pow_zero, AlgEquiv.one_apply, sub_self, map_zero]
      exact (Valuation.pos_iff _).2 hw
    | succ i ih =>
      have hz : (τ ^ i) w ≠ 0 := by
        intro h0
        rw [h0] at ih
        simp at ih
      have heq : A.valuation ((τ ^ i) w) = A.valuation w := by
        have h3 : (τ ^ i) w = w + ((τ ^ i) w - w) := by ring
        rw [h3]
        exact Valuation.map_add_eq_of_lt_left _ ih
      have e : (τ ^ (i + 1)) w - w = (τ ((τ ^ i) w) - (τ ^ i) w) + ((τ ^ i) w - w) := by
        rw [pow_succ', AlgEquiv.mul_apply]; ring
      rw [e]
      calc A.valuation ((τ ((τ ^ i) w) - (τ ^ i) w) + ((τ ^ i) w - w))
          ≤ max (A.valuation (τ ((τ ^ i) w) - (τ ^ i) w)) (A.valuation ((τ ^ i) w - w)) := Valuation.map_add _ _ _
        _ < A.valuation w := max_lt (by rw [← heq]; exact hτ' _ hz) ih
  have htel : ∀ k : ℕ, (τ ^ k) y - y = ∑ j ∈ Finset.range k, (τ ^ j) (τ y - y) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, map_sub, pow_succ, AlgEquiv.mul_apply]
      ring
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hp1 : p = 1 := by simpa using hn
    rw [hp1] at hp
    simp at hp
  have hsum : ∑ j ∈ Finset.range n, (τ ^ j) (τ y - y) = 0 := by
    rw [← htel n, hy, sub_self]
  have hnd : (n : Ω) * (τ y - y) = -∑ j ∈ Finset.range n, ((τ ^ j) (τ y - y) - (τ y - y)) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range]
    simp
  have hvd0 : A.valuation (τ y - y) ≠ 0 := (Valuation.ne_zero_iff _).2 hd0
  have hlt : A.valuation ((n : Ω) * (τ y - y)) < A.valuation (τ y - y) := by
    rw [hnd, Valuation.map_neg]
    exact Valuation.map_sum_lt _ hvd0 (fun j _ => hpow _ hd0 j)
  have hvn : A.valuation (n : Ω) < 1 := by
    rw [map_mul] at hlt
    have hvd : 0 < A.valuation (τ y - y) := (Valuation.pos_iff _).2 hd0
    by_contra h
    push_neg at h
    have h5 := mul_le_mul' h (le_refl (A.valuation (τ y - y)))
    rw [one_mul] at h5
    exact absurd hlt (not_lt.2 h5)
  have hbez : (1 : Ω) = ((Nat.gcdA n p : ℤ) : Ω) * (n : Ω) + ((Nat.gcdB n p : ℤ) : Ω) * (p : Ω) := by
    have h := Nat.gcd_eq_gcd_ab n p
    rw [Nat.Coprime.gcd_eq_one hn] at h
    have h' := congrArg (fun z : ℤ => (z : Ω)) h
    push_cast at h'
    linear_combination h'
  have hint : ∀ z : ℤ, A.valuation (z : Ω) ≤ 1 := fun z => by
    have h6 := A.valuation_le_one (z : A)
    simpa using h6
  have hlt1 : A.valuation (((Nat.gcdA n p : ℤ) : Ω) * (n : Ω) + ((Nat.gcdB n p : ℤ) : Ω) * (p : Ω)) < 1 := by
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' (hint _) le_rfl) (by rw [one_mul]; exact hvn)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul' (hint _) le_rfl) (by rw [one_mul]; exact hp)
  rw [← hbez, map_one] at hlt1
  exact lt_irrefl _ hlt1

