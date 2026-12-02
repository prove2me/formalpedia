-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_10
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:32.147167+00:00
-- url     : https://prove2.me/submissions/1d0c4b5f-625a-4b9b-a24c-9383bcf4cb49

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
    (gramCertificates 10).wLower = 3 / 4 := rfl
end Besicovitch
