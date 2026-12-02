-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_16
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:40.282418+00:00
-- url     : https://prove2.me/submissions/e6eb054f-9618-4e05-b960-e153d4f9354b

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
    (gramCertificates 16).pUpper = 7 / 10 := rfl
end Besicovitch
