-- Prove2me | solution 1 for ElliottHalberstam.inv_totient_mul_primSq_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:07:14.614715+00:00
-- url     : https://prove2.me/submissions/a52f5546-fd3a-4f39-be7d-39e2307da3f1

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- A primitive character to a modulus `q ≥ 2` is non-principal. -/
theorem ne_one_of_isPrimitive {q : ℕ} [NeZero q] (hq : 2 ≤ q) {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
  omega

end ElliottHalberstam
end

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical
theorem solution {B C : ℝ}
    (hSW : ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiChar x χ‖ ≤ C * x / Real.log x ^ B)
    {x : ℝ} (hx : 2 < x) {d : ℕ} (hd : 2 ≤ d) (hdB : (d : ℝ) ≤ Real.log x ^ B) :
    ((d.totient : ℝ))⁻¹ * primSq x d ≤ (C * x / Real.log x ^ B) ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hφ : (0 : ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hbound : ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive),
      ‖psiChar x χ‖ ^ 2 ≤ (C * x / Real.log x ^ B) ^ 2 := by
    intro χ hχ
    have h := hSW x hx d (by omega) hdB χ (ne_one_of_isPrimitive hd (mem_filter.1 hχ).2)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hcard : (((univ : Finset (DirichletCharacter ℂ d)).filter (·.IsPrimitive)).card : ℝ) ≤
      d.totient := by
    have h := DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    rw [Nat.card_eq_fintype_card] at h
    exact_mod_cast (card_filter_le _ _).trans (by rw [card_univ, h])
  have := sum_le_sum hbound
  rw [sum_const, nsmul_eq_mul] at this
  rw [inv_mul_eq_div, div_le_iff₀ hφ]
  calc primSq x d ≤ _ := this
    _ ≤ (d.totient : ℝ) * (C * x / Real.log x ^ B) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring
