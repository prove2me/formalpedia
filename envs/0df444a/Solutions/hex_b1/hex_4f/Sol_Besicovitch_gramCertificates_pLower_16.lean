-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_16
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:39.678453+00:00
-- url     : https://prove2.me/submissions/0f322578-44fc-4437-9afe-af9770175a9c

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
    (gramCertificates 16).pLower = 3 / 5 := rfl
end Besicovitch
