-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:08.423372+00:00
-- url     : https://prove2.me/submissions/57a3b77a-d6a1-4ef8-8b8f-78e95700e0f9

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
    (gramCertificates 19).pLower = 7 / 10 := rfl
end Besicovitch
