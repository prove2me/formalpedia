-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:15.820269+00:00
-- url     : https://prove2.me/submissions/24cbc1ad-828b-47f9-94af-eb7ae9448030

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
    (gramCertificates 4).wLower = 3 / 4 := rfl
end Besicovitch
