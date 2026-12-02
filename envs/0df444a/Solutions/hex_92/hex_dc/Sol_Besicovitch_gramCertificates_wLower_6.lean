-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_6
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:41.596152+00:00
-- url     : https://prove2.me/submissions/0f561bd3-ad71-4ca1-a976-b4460b51118d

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
    (gramCertificates 6).wLower = 9 / 10 := rfl
end Besicovitch
