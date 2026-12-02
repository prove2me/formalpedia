-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:58.517858+00:00
-- url     : https://prove2.me/submissions/53ebed30-839a-4a9e-9bb5-c28f86205337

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
    (gramCertificates 12).wLower = 9 / 10 := rfl
end Besicovitch
