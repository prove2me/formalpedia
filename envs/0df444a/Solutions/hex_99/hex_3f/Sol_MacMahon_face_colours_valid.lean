-- Prove2me | solution 1 for MacMahon.face_colours_valid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:58:37.945268+00:00
-- url     : https://prove2.me/submissions/f8e19391-23b0-4140-8b90-9197cad2c855

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations

set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon
namespace MacMahon
theorem _root_.solution : ∀ i j : Label, i ≠ j →
    Function.Injective (faceColours i j) ∧ ∀ f : Fin 6, faceColours i j f ≠ 0 := by
  decide +kernel
end MacMahon
