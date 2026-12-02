-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:52.007719+00:00
-- url     : https://prove2.me/submissions/d58a011e-c312-4a66-bc7e-3a9750569c98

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
    (gramCertificates 2).wLower = 3 / 5 := rfl
end Besicovitch
