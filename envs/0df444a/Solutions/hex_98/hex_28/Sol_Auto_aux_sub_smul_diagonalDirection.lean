-- Prove2me | solution 1 for Auto.aux_sub_smul_diagonalDirection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:31:53.268871+00:00
-- url     : https://prove2.me/submissions/e3313663-eb40-48eb-8581-0132d0244639

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (k : ℕ) (i : Fin k)
    (y : RealVector k × RealVector k) (q : ℝ) :
    y - q • diagonalDirection k i = aux_diagonalShift y i q := by
  apply Prod.ext
  · funext j
    change y.1 j - q * (Pi.single i 1 : RealVector k) j =
      Function.update y.1 i (y.1 i - q) j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  · funext j
    change y.2 j - q * (Pi.single i 1 : RealVector k) j =
      Function.update y.2 i (y.2 i - q) j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
end Auto
