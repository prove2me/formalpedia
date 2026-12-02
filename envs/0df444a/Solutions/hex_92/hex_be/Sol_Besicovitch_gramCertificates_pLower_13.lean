-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_13
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:59.61065+00:00
-- url     : https://prove2.me/submissions/83cd728d-1445-4744-b315-87e7c10b6faa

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
    (gramCertificates 13).pLower = 3 / 5 := rfl
end Besicovitch
