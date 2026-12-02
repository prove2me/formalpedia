-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_8
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:00.477155+00:00
-- url     : https://prove2.me/submissions/cdaa82b7-2448-4fea-a28f-2bf602074fe4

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
    (gramCertificates 8).pLower = 1 / 2 := rfl
end Besicovitch
