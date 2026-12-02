-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:25.538235+00:00
-- url     : https://prove2.me/submissions/1c74d83b-b68d-44c3-9210-9ed929949ef5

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
    (gramCertificates 9).wUpper = 3 / 4 := rfl
end Besicovitch
