-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:11.746953+00:00
-- url     : https://prove2.me/submissions/0dba6c27-10b4-40dc-ab7f-0b0afc832950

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
    (gramCertificates 19).wLower = 4 / 5 := rfl
end Besicovitch
