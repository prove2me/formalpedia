-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_20
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:17.473699+00:00
-- url     : https://prove2.me/submissions/259b4be8-a1cc-4584-9d09-3c8e63250a43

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
    (gramCertificates 20).wLower = 9 / 10 := rfl
end Besicovitch
