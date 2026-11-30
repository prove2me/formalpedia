-- Prove2me | solution 1 for BooleanIsoperimetry.lowerSatDownFixed_descent_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:43:51.843533+00:00
-- url     : https://prove2.me/submissions/3d5da242-22f1-4a2d-9e4b-8aea421422ba

module
public import Definitions.hex_1e.hex_18.Def_LeanPool_BooleanIsoperimetry_SimplicialCompression
public import Definitions.hex_76.hex_50.Def_LeanPool_BooleanIsoperimetry_LayerWindows
public import Definitions.hex_7f.hex_2f.Def_LeanPool_BooleanIsoperimetry_Cascade
public import Mathlib.Combinatorics.SetFamily.Compression.UV
public import Definitions.hex_36.hex_90.Def_LeanPool_BooleanIsoperimetry_Macaulay
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_81.hex_94.Def_LeanPool_BooleanIsoperimetry_Compression
public import Theorems.hex_21.hex_96.Thm_BooleanIsoperimetry_paperLevelBlockMove_card
public import Theorems.hex_71.hex_eb.Thm_BooleanIsoperimetry_paperLevelBlockMove_neighborhood_card_le
public import Theorems.hex_eb.hex_c1.Thm_BooleanIsoperimetry_paperLevelBlockMove_potential_lt
public import Theorems.hex_75.hex_53.Thm_BooleanIsoperimetry_not_lowerLevelSaturated_exists_paperLevelBlock
public import Theorems.hex_04.hex_24.Thm_BooleanIsoperimetry_coordinateDown_card_eq
public import Theorems.hex_82.hex_56.Thm_BooleanIsoperimetry_coordinateDown_neighborhood_card_le
public import Theorems.hex_8f.hex_60.Thm_BooleanIsoperimetry_coordinateDown_potential_lt_of_ne
public import Theorems.hex_32.hex_1b.Thm_BooleanIsoperimetry_coordinateDown_spec


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open scoped FinsetFamily
open Finset
open BooleanIsoperimetry
namespace BooleanIsoperimetry
theorem _root_.solution {N : ℕ} (A : Finset (Cube N))
    (h : ¬ (IsCoordinateDownFixed A ∧ IsLowerLevelSaturated A)) :
    ∃ A' : Finset (Cube N), A'.card = A.card ∧
      (neighborhood 1 A').card ≤ (neighborhood 1 A).card ∧
      compressionPotential A' < compressionPotential A := by
  by_cases hdf : IsCoordinateDownFixed A
  · have hl : ¬ IsLowerLevelSaturated A := fun hlsat => h ⟨hdf, hlsat⟩
    obtain ⟨A', U, V, hmove⟩ := not_lowerLevelSaturated_exists_paperLevelBlock A hdf hl
    exact ⟨A', paperLevelBlockMove_card hmove,
      paperLevelBlockMove_neighborhood_card_le hmove, paperLevelBlockMove_potential_lt hmove⟩
  · unfold IsCoordinateDownFixed at hdf
    push Not at hdf
    obtain ⟨i, hi⟩ := hdf
    have hne : coordinateDown i A ≠ A := by
      intro heq
      have hspec := coordinateDown_spec i A
      rw [heq] at hspec
      exact hi hspec
    exact ⟨coordinateDown i A, coordinateDown_card_eq (coordinateDown_spec i A),
      coordinateDown_neighborhood_card_le (coordinateDown_spec i A),
      coordinateDown_potential_lt_of_ne i A hne⟩
end BooleanIsoperimetry
