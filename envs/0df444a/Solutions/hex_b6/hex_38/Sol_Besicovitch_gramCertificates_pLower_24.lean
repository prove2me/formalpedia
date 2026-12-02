-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_24
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:59.83462+00:00
-- url     : https://prove2.me/submissions/ceba914d-2ac3-4741-8ae8-be184e60027e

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
    (gramCertificates 24).pLower = 4 / 5 := rfl
end Besicovitch
