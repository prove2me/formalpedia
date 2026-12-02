-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:12.519959+00:00
-- url     : https://prove2.me/submissions/e8fed4de-809c-41fb-b17c-178735d4756d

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
    (gramCertificates 3).wUpper = 3 / 4 := rfl
end Besicovitch
