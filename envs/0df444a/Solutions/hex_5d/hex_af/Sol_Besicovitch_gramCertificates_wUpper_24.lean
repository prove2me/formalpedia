-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_24
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:05.453167+00:00
-- url     : https://prove2.me/submissions/4ec21f3b-346b-4c61-b433-2938bfe2b91b

module
public import Definitions.hex_76.hex_61.Def_Besicovitch_SixPoint_GramCertificateCore
public import Definitions.hex_a8.hex_36.Def_Besicovitch_SixPoint_GramCertificateData

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
namespace Besicovitch
theorem _root_.solution :
    (gramCertificates 24).wUpper = 9 / 10 := rfl
end Besicovitch
