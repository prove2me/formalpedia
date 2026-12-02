-- Prove2me | solution 1 for UnitaryProducts.norm_sub_le_of_norm_sub_le_off_countable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:01.473764+00:00
-- url     : https://prove2.me/submissions/76eb79e7-e338-4a2a-8dbf-8569ef0597d9

module
public import Mathlib
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Theorems.hex_93.hex_53.Thm_UnitaryProducts_norm_le_one_of_hermitian_off_countable
public import Theorems.hex_f2.hex_57.Thm_UnitaryProducts_norm_sub_le_off_countable_of_contraction

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set MeasureTheory NormedSpace
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution {K K' U U' : ℝ → 𝕄} {a b η : ℝ}
    (S : Set ℝ) (hS : S.Countable) (hab : a ≤ b) (hK : ∀ t ∈ Icc a b, t ∉ S → (K t).IsHermitian)
    (hK' : ∀ t ∈ Icc a b, t ∉ S → (K' t).IsHermitian)
    (hUc : ContinuousOn U (Icc a b)) (hU'c : ContinuousOn U' (Icc a b))
    (hU : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U (-I • (K t * U t)) (Icc a b) t)
    (hU' : ∀ t ∈ Icc a b, t ∉ S → HasDerivWithinAt U' (-I • (K' t * U' t)) (Icc a b) t) (hUa : ‖U
      a‖ ≤ 1)
    (hη : ∀ t ∈ Icc a b, t ∉ S → ‖K t - K' t‖ ≤ η) :
    ‖U b - U' b‖ ≤ ‖U a - U' a‖ + η * (b - a) :=
  norm_sub_le_off_countable_of_contraction S hS hab hK' hUc hU'c hU hU'
    (norm_le_one_of_hermitian_off_countable S hS hK hUc hU hUa) hη
end UnitaryProducts
