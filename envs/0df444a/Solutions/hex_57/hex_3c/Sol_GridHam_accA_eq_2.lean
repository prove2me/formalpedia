-- Prove2me | solution 2 for GridHam.accA_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:43:48.139685+00:00
-- url     : https://prove2.me/submissions/34a33941-3855-4abf-b3f7-b8373564db78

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
  first | rfl | exact Iff.rfl | (ext; rfl)
