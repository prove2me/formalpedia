-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:52.739944+00:00
-- url     : https://prove2.me/submissions/3b1bf009-3964-4b38-bd19-ee876e58b4f3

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
    (gramCertificates 12).pLower = 1 / 2 := rfl
end Besicovitch
