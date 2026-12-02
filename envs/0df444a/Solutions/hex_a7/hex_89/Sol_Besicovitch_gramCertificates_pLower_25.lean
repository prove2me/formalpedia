-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_25
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:08.241907+00:00
-- url     : https://prove2.me/submissions/6327abea-2071-46ec-a4ad-6b84922fee58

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
    (gramCertificates 25).pLower = 4 / 5 := rfl
end Besicovitch
