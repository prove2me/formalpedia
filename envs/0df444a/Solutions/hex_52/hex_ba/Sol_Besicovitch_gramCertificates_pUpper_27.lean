-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_27
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:31.35731+00:00
-- url     : https://prove2.me/submissions/ffbda59d-ae75-4e1a-931d-12f7fe940717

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
    (gramCertificates 27).pUpper = 13 / 20 := rfl
end Besicovitch
