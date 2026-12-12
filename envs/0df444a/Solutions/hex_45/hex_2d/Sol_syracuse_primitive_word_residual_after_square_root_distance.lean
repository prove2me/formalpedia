-- Prove2me | solution 1 for syracuse_primitive_word_residual_after_square_root_distance
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-12T00:59:46.824952+00:00
-- url     : https://prove2.me/submissions/8bc785f4-ec37-4319-9b02-ccac547f83dd
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod
import Theorems.hex_29.hex_f9.Thm_syracuse_primitive_word_rotation_denominator
import Theorems.hex_07.hex_14.Thm_syracuse_primitive_word_residual_after_modular_returns

/-!
# Restricting nondivisibility to the modular return conditions

For an integral word the logarithmic charge for the reduced denominator
vanishes. The coordinates give the period threshold. The implication
below takes the proved rotation inequalities as an explicit parameter.
-/

set_option autoImplicit false

namespace SyracuseReturn

/-- The cyclic and return inequalities evaluated at denominator one. -/
def passes_returns (w : List ℕ) : Prop :=
    ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let q := Nat.log 2 p
      let B := (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E')))

/-- The bounds on the reduced denominator entail the stronger word tests
when the power gap divides the constant. -/
theorem to_returns (w : List ℕ) (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hcompare : ∀ t : ℕ, 0 < t → t < w.length →
      let p := w.length
      let D := 2 ^ w.sum - 3 ^ p
      let K := D / Nat.gcd D (syracuseAffineConstant w)
      let q := Nat.log 2 p
      let B := Nat.clog 2 K + (if p < 2^23 then q+25 else if p < 2^39 then q+43 else 177+76*q)
      let d := ((Finset.range p).filter (fun i =>
        w.getD (i % p) 0 ≠ w.getD ((i+t) % p) 0)).card
      let E := ∑ i ∈ Finset.range p, (w.getD ((i+t) % p) 0 - w.getD (i % p) 0)
      let r := min t (p-t)
      117*p*200^d ≤ (317^d-200^d)*(200*B + min (117*r) (200*E)) ∧
      (100*B ≤ p → 4 ≤ d) ∧
      (D ∣ syracuseAffineConstant w → 190537 ≤ p →
        4 ≤ d ∧ 9 ≤ E ∧ (r ≤ 48 → 17 ≤ d)) ∧
      (∀ k N : ℕ, 0 < k → N ≤ p →
        let ρ := fun j : ℕ => min ((j*t)%p) (p-(j*t)%p)
        let b := ρ k
        let E' := ∑ i ∈ Finset.range p, (w.getD ((i+b) % p) 0 - w.getD (i % p) 0)
        0 < b → (∀ j : ℕ, 0 < j → j < k → N ≤ ρ j) →
          117*(N+1)*200^(d+1) ≤ (317^(d+1)-200^(d+1))*(200*B + min (117*b) (200*E'))))
    (hdiv : (2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w) :
    passes_returns w := by
  have hp : 190537 ≤ w.length := by
    obtain ⟨a,b,ha,hb,hlen,_⟩ := hcoords
    omega
  let D := 2 ^ w.sum - 3 ^ w.length
  have hg : Nat.gcd D (syracuseAffineConstant w) = D :=
    Nat.dvd_antisymm (Nat.gcd_dvd_left _ _) (Nat.dvd_gcd (dvd_refl _) hdiv)
  have hk : Nat.clog 2 (D / Nat.gcd D (syracuseAffineConstant w)) = 0 := by
    rw [hg, Nat.div_self (Nat.sub_pos_of_lt hgap)]
    decide
  unfold D at hk
  intro t ht₀ ht
  have h := hcompare t ht₀ ht
  dsimp only at h
  rw [hk, Nat.zero_add] at h
  exact ⟨h.1, h.2.2.1 hdiv hp, h.2.2.2⟩

end SyracuseReturn

theorem solution (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hrotated : ∀ i : ℕ, i < w.length →
      6148849664 * (2 ^ w.sum - 3 ^ w.length) ≤ syracuseAffineConstant (w.rotate i))
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hruns : 44 ≤ (w.filter (fun a => 2 ≤ a)).length)
    (hperiod : w.length * 3^(w.filter (fun a => 2 ≤ a)).length <
      5^(w.filter (fun a => 2 ≤ a)).length)
    (hcharge : (6148849664 : ℝ) * ((w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3) <
      (w.filter (fun a => 2 ≤ a)).length)
    (hstrip : (w.sum : ℝ) * Real.log 2 - (w.length : ℝ) * Real.log 3 < 2/3)
    (hedits : ∀ d : ℕ, 36 * w.length < 25 *
      ((Finset.range w.length).filter (fun i =>
        (w.rotate d).getD i 0 ≠ (i+1)*w.sum/w.length - i*w.sum/w.length)).card ^ 2) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by
  intro hdiv
  have hrot := syracuse_primitive_word_rotation_denominator w hpositive hprimitive hgap
  have hr := SyracuseReturn.to_returns w hgap hcoords hrot hdiv
  exact syracuse_primitive_word_residual_after_modular_returns w hpositive hprimitive hgap hrotated
    hcoords hruns hperiod hcharge hstrip hedits hr hdiv
