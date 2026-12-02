-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_17
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:49.126979+00:00
-- url     : https://prove2.me/submissions/dd13abdf-953d-48ac-a26a-177f9151410c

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
    (gramCertificates 17).pUpper = 3 / 4 := rfl
end Besicovitch
