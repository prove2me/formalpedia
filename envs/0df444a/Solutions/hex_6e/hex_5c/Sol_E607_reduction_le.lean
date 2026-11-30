-- Prove2me | solution 1 for E607.reduction_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:48:43.335202+00:00
-- url     : https://prove2.me/submissions/afe87c6f-da9c-4432-99ab-c96b6cbf01b9

module
public import Mathlib
public import Definitions.hex_ea.hex_de.Def_Erdos607_Solution
public import Theorems.hex_64.hex_61.Thm_E607_A_in_pbdProfileSets

set_option autoImplicit true
@[expose] public section
open Set Finset
attribute [instance] Classical.propDecidable
open E607
namespace E607
theorem _root_.solution (n : ℕ) :
    (achievable n).ncard ≤ (pbdProfileSets n).card := by
  have hsub : achievable n ⊆ (↑(pbdProfileSets n) : Set (Finset ℕ)) := by
    intro S hS
    obtain ⟨P, hP, hS⟩ := hS
    have hmem := A_in_pbdProfileSets n P hP
    simpa [achievable, hS] using hmem
  have hncard : (achievable n).ncard ≤ (↑(pbdProfileSets n) : Set (Finset ℕ)).ncard :=
    ncard_le_ncard hsub
  have hncard2 : (↑(pbdProfileSets n) : Set (Finset ℕ)).ncard = (pbdProfileSets n).card := by
    simp [ncard_coe_finset]
  simpa [hncard2] using hncard
end E607
