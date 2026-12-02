-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:40.374351+00:00
-- url     : https://prove2.me/submissions/38ff8505-35c1-4b90-811d-97138823d628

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
    (gramCertificates 1).pLower = 967 / 2500 := rfl
end Besicovitch
