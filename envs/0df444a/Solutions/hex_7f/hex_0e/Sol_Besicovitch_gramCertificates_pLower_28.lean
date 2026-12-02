-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_28
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:36.786073+00:00
-- url     : https://prove2.me/submissions/d11b4506-48ee-4a8b-8d6d-430ae80f74af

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
    (gramCertificates 28).pLower = 3 / 5 := rfl
end Besicovitch
