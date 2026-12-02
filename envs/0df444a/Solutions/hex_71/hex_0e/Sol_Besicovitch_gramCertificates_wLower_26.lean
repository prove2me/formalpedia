-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_26
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:27.033309+00:00
-- url     : https://prove2.me/submissions/541745c9-f500-42de-8cc4-eb8384acfe42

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
    (gramCertificates 26).wLower = 9 / 10 := rfl
end Besicovitch
