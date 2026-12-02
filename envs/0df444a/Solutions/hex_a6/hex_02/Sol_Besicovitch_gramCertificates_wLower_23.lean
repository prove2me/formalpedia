-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:57.302725+00:00
-- url     : https://prove2.me/submissions/efa77b98-1b4b-4a1b-b5b9-fc8e2d1cf04e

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
    (gramCertificates 23).wLower = 9 / 10 := rfl
end Besicovitch
