-- Prove2me | solution 3 for GridHam.accA_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:30:49.144839+00:00
-- url     : https://prove2.me/submissions/58ad5e0c-554c-41d7-aed1-35d345320dae

module
public import Definitions.hex_39.hex_16.Def_GridHam_Arith
public import Definitions.hex_93.hex_cd.Def_GridHam_PrimeTable
public import Definitions.hex_ef.hex_38.Def_GridHam_Reduction
set_option autoImplicit true
@[expose] public section
public section
open GridHam
theorem solution (w h sx sy tx ty : ℕ) :
    AccA w h sx sy tx ty ↔ CCA w h sx sy tx ty ∧ ¬ ForbA w h sx sy tx ty := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold AccA; try unfold CCA; try unfold ForbA; first | tauto | simp_all | grind | aesop)
