-- Prove2me | solution 1 for DirichletBridge.variationalCountingFunction_finite
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:24:28.394953+00:00
-- url     : https://prove2.me/submissions/2d79cc70-5380-4b12-89a1-7af714958e2a

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_15.hex_78.Thm_DirichletBridge_countingSet_finite_of_growth
public import Theorems.hex_45.hex_22.Thm_DirichletBridge_strict_polya_real

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open DirichletBridge
open MeasureTheory Set Real
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hopen : IsOpen Ω)
    (hne : Ω.Nonempty) (hbdd : Bornology.IsBounded Ω)
    (hsc : SimplyConnectedSpace Ω) (E : ℝ) :
    (countingSet (variationalEigenvalue Ω) E).Finite := by
  have ha : 0 < (volume Ω).toReal :=
    ENNReal.toReal_pos_iff.mpr ⟨hopen.measure_pos volume hne, hbdd.measure_lt_top⟩
  exact countingSet_finite_of_growth _ ha (by positivity)
    (strict_polya_real Ω hopen hne hbdd hsc) E
end DirichletBridge
