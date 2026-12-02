-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_18
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:51.740836+00:00
-- url     : https://prove2.me/submissions/9c2e92d9-678b-4b32-8572-a65e7494599b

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
    (gramCertificates 18).pLower = 7 / 10 := rfl
end Besicovitch
