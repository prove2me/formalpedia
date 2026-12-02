-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_27
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:34.601367+00:00
-- url     : https://prove2.me/submissions/2f21a858-a895-4c30-bca1-0e8c3a752b71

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
    (gramCertificates 27).wLower = 3 / 5 := rfl
end Besicovitch
