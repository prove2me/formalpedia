-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_29
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:54.3881+00:00
-- url     : https://prove2.me/submissions/7ded4f4c-c90e-40f6-9a09-218f089bcab5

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
    (gramCertificates 29).pUpper = 7 / 10 := rfl
end Besicovitch
