-- Prove2me | solution 1 for Noncomputability.Advances.Strong.manuscript_decoding
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T07:19:55.516807+00:00
-- url     : https://prove2.me/submissions/c996b6e1-ba95-46a7-b1e5-3800b031ccda

import Definitions.hex_45.hex_d6.Def_NCCode07
import Definitions.hex_3f.hex_ca.Def_NCCode06
import Definitions.hex_07.hex_5b.Def_NCCriterion
import Definitions.hex_66.hex_80.Def_NCInterfaces
import Definitions.hex_aa.hex_8a.Def_NCOverlap
import Mathlib.Data.Nat.Log

/- Manuscript.Decoding -/
section
/-!
# Decoding above capacity

The Pauli extension in (22) works at every rate and blocklength. At length
`n + 1`, the auxiliary count `a` divides the block output dimension exactly.
The exponent uses the prescribed ceiling count `m`.
-/

namespace Noncomputability.Advances.Strong
open Nonadditivity RegularizedHolevo

theorem manuscript_decoding :
    ∃ (M : Channel → Channel) (f : MatrixCode → MatrixCode), Computable f ∧
      (∀ s T, Encodes s T → Encodes (f s) (M T)) ∧ ∀ T,
        let D := Nat.clog 2 T.output
        (M T).output = 2 ^ D ∧
        (∀ n, (M T).c n = (D : ℝ) - T.h n) ∧
        (M T).C = (D : ℝ) - T.hInf ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ D →
          let r := (D : ℝ) - R
          (∀ n : ℕ,
            let m := count r n
            let k := rankBudget R n
            let a := (2 ^ D) ^ (n + 1) / k
            a * k = (2 ^ D) ^ (n + 1) ∧ m ≤ a ∧ a < 2 * m ∧
            overlap T R n / 2 ≤ success (positiveTensorPower (M T).kraus n) a ∧
            success (positiveTensorPower (M T).kraus n) a ≤ 2 * overlap T R n ∧
            overlap T R n / 2 ≤ block (M T) r n ∧ block (M T) r n ≤ 3 * overlap T R n) ∧
          HasExponent (M T) r (-Scalar.log2 (Lambda T R)) ∧
          ((M T).C < r → 0 < -Scalar.log2 (Lambda T R) ∧
            -Scalar.log2 (Lambda T R) ≤ r - (M T).C) := by
  refine ⟨extension, code, code_rec.to_comp, fun _ _ h => encodes_extension h, ?_⟩
  intro T D
  refine ⟨rfl, extension_c T, extension_C T, ?_⟩
  intro R hR hD r
  have hp := prescribed_bounds T R hR hD
  refine ⟨?_, hasExponent_of_bounds T (extension T) R r hR hp, ?_⟩
  · intro n
    obtain ⟨he, hl, hu⟩ := counts hR hD n
    have ha := Nat.div_eq_of_eq_mul_left (rankBudget_pos R n) he.symm
    obtain ⟨lower, upper⟩ := dyadic_bounds T R hR hD n
    dsimp only
    rw [ha]
    exact ⟨he, hl, hu, lower, upper, hp n⟩
  · unfold r D
    rw [extension_C, bits, sub_lt_sub_iff_left, sub_sub_sub_cancel_left]
    exact decay_loss T R hR

end Noncomputability.Advances.Strong
end

open Noncomputability Noncomputability.Advances Noncomputability.Advances.Strong
open Nonadditivity RegularizedHolevo

theorem solution :
    ∃ (M : Channel → Channel) (f : MatrixCode → MatrixCode), Computable f ∧
      (∀ s T, Encodes s T → Encodes (f s) (M T)) ∧ ∀ T,
        let D := Nat.clog 2 T.output
        (M T).output = 2 ^ D ∧
        (∀ n, (M T).c n = (D : ℝ) - T.h n) ∧
        (M T).C = (D : ℝ) - T.hInf ∧
        ∀ R : ℝ, 0 ≤ R → R ≤ D →
          let r := (D : ℝ) - R
          (∀ n : ℕ,
            let m := count r n
            let k := rankBudget R n
            let a := (2 ^ D) ^ (n + 1) / k
            a * k = (2 ^ D) ^ (n + 1) ∧ m ≤ a ∧ a < 2 * m ∧
            overlap T R n / 2 ≤ success (positiveTensorPower (M T).kraus n) a ∧
            success (positiveTensorPower (M T).kraus n) a ≤ 2 * overlap T R n ∧
            overlap T R n / 2 ≤ block (M T) r n ∧ block (M T) r n ≤ 3 * overlap T R n) ∧
          HasExponent (M T) r (-Scalar.log2 (Lambda T R)) ∧
          ((M T).C < r → 0 < -Scalar.log2 (Lambda T R) ∧
            -Scalar.log2 (Lambda T R) ≤ r - (M T).C) :=
  @Noncomputability.Advances.Strong.manuscript_decoding
