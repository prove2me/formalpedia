-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_26
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:23.175092+00:00
-- url     : https://prove2.me/submissions/4002af5a-5a54-463a-a410-7ce6d862bc82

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
    (gramCertificates 26).pLower = 9 / 10 := rfl
end Besicovitch
