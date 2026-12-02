-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_29
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:58.190929+00:00
-- url     : https://prove2.me/submissions/0227823a-fc83-42ab-b2bd-96d34c79d172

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
    (gramCertificates 29).wUpper = 7 / 10 := rfl
end Besicovitch
