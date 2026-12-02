-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_28
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:48.036166+00:00
-- url     : https://prove2.me/submissions/94bd6ecc-1ab0-4aae-8ba1-e543a05b9e88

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
    (gramCertificates 28).wLower = 13 / 20 := rfl
end Besicovitch
