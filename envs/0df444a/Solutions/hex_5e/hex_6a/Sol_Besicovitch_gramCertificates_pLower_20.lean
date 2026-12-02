-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_20
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:16.391796+00:00
-- url     : https://prove2.me/submissions/18058bdb-96d5-499e-a8c9-51defe671fab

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
    (gramCertificates 20).pLower = 7 / 10 := rfl
end Besicovitch
