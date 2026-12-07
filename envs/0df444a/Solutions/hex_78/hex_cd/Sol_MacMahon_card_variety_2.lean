-- Prove2me | solution 2 for MacMahon.card_variety
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:49.819857+00:00
-- url     : https://prove2.me/submissions/5cbcc223-80a0-4be3-90ca-6ff27b9e55f5

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
set_option autoImplicit true
@[expose] public section
public section
open MacMahon
theorem solution : Fintype.card Variety = 30 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
