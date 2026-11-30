-- Prove2me | solution 1 for GrothendieckBessel.besselGram_finite_positive_contraction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:34:22.747388+00:00
-- url     : https://prove2.me/submissions/df3cf800-67bf-4764-8d33-75ae978cd947

import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
import Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
import Theorems.hex_41.hex_2b.Thm_GrothendieckBessel_besselGram_conj_symm
import Theorems.hex_fe.hex_93.Thm_GrothendieckBessel_besselGram_quadratic_eq_norm_sq

set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate
open GrothendieckBessel
universe u
namespace GrothendieckBessel
theorem _root_.solution
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) (hx : BesselSequenceBoundOne x) :
    FiniteHermitianPositiveContraction (besselGram x) := by
  constructor
  · exact besselGram_conj_symm x
  · intro F c
    rw [besselGram_quadratic_eq_norm_sq x F c]
    exact ⟨sq_nonneg _, hx F c⟩
end GrothendieckBessel
