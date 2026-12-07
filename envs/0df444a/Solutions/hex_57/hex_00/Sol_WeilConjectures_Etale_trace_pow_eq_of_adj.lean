-- Prove2me | solution 1 for WeilConjectures.Etale.trace_pow_eq_of_adj
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-07T14:25:12.346019+00:00
-- url     : https://prove2.me/submissions/7537ffe8-86dc-4ea5-b585-b5d51d362c39

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_61.hex_f3.Def_WeilConjectures_Etale_PadicSystems
import Definitions.hex_b5.hex_dd.Def_WeilConjectures_Etale_TateBases
set_option autoImplicit false

section

noncomputable section

open scoped BigOperators

namespace WeilConjectures.Etale

variable {ℓ : ℕ} [Fact ℓ.Prime] {r : ℕ} {A : Type*} [AddCommGroup A]
  (hdiv : ∀ y : A, ∃ x, ℓ • x = y)
  (hcard : ∀ ν, Nat.card (WeilConjectures.Etale.tors A (ℓ ^ (ν + 1))) = ℓ ^ (r * (ν + 1)))

variable (β : ∀ ν : ℕ, WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ WeilConjectures.Etale.tors A (ℓ ^ (ν + 1)) →+ ZMod (ℓ ^ (ν + 1)))
  (hβ : ∀ ν x y, β ν (WeilConjectures.Etale.mulL ℓ ν x) (WeilConjectures.Etale.mulL ℓ ν y) = WeilConjectures.Etale.redZ ν (β (ν + 1) x y))

theorem _root_.solution {R : Type*} [CommRing R] {Aₘ Bₘ Mₘ : Matrix (Fin r) (Fin r) R}
    (hadj : Aₘ.transpose * Bₘ = Bₘ * Mₘ) (hB : IsUnit Bₘ.det) (m : ℕ) :
    (Aₘ ^ m).trace = (Mₘ ^ m).trace := by
  have hAt : Aₘ.transpose = Bₘ * Mₘ * Bₘ⁻¹ := by
    rw [← hadj, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
  have hpow : (Aₘ.transpose) ^ m = Bₘ * Mₘ ^ m * Bₘ⁻¹ := by
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.mul_nonsing_inv _ hB]
    | succ m ih =>
      rw [pow_succ, ih, hAt, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Bₘ⁻¹ Bₘ, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
  rw [← Matrix.trace_transpose, Matrix.transpose_pow, hpow, Matrix.trace_mul_cycle,
    Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]

end WeilConjectures.Etale

end

end
