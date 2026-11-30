-- Prove2me | solution 1 for MacMahon.card_variety
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:44:52.146317+00:00
-- url     : https://prove2.me/submissions/278a541f-7c05-4024-9675-e0c2f3512876

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution : Fintype.card Variety = 30 := by decide +kernel
end MacMahon
