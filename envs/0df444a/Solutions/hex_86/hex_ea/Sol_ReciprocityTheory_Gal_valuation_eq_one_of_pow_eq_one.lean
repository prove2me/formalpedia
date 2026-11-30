-- Prove2me | solution 1 for ReciprocityTheory.Gal.valuation_eq_one_of_pow_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-22T20:29:39.260592+00:00
-- url     : https://prove2.me/submissions/7abbdcb3-a6f7-4a98-8c97-8331f0b96094

import Mathlib
import Definitions.hex_ab.hex_2d.Def_ReciprocityTheory_GaloisValuations_GlobalA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Pointwise
open ReciprocityTheory ReciprocityTheory.Gal
variable {Ω : Type*} [Field Ω]
namespace ReciprocityTheory.Gal
theorem _root_.solution (A : ValuationSubring Ω) {N : ℕ} (hN0 : N ≠ 0) {b : Ω}
    (hb : b ^ N = 1) : A.valuation b = 1 := by
  have h1 : A.valuation b ^ N = 1 := by rw [← Valuation.map_pow, hb, Valuation.map_one]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero hN0
  rw [pow_succ] at h1
  rcases lt_trichotomy (A.valuation b) 1 with hlt | heq | hgt
  · exfalso
    have h2 : A.valuation b ^ M * A.valuation b ≤ A.valuation b :=
      mul_le_of_le_one_left' (pow_le_one' hlt.le M)
    rw [h1] at h2
    exact absurd hlt (not_lt.2 h2)
  · exact heq
  · exfalso
    have h2 : A.valuation b ≤ A.valuation b ^ M * A.valuation b :=
      le_mul_of_one_le_left' (one_le_pow_of_one_le' hgt.le M)
    rw [h1] at h2
    exact absurd hgt (not_lt.2 h2)
end ReciprocityTheory.Gal
