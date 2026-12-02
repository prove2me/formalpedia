-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_22
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:42.147147+00:00
-- url     : https://prove2.me/submissions/bb9932e0-1a62-4976-82bc-6c3becd7b189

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
    (gramCertificates 22).wLower = 4 / 5 := rfl
end Besicovitch
