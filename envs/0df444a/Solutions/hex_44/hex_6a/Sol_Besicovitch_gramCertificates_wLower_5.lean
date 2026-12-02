-- Prove2me | solution 1 for Besicovitch.gramCertificates_wLower_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:34.414833+00:00
-- url     : https://prove2.me/submissions/576c1b13-29de-4361-9918-060fecc17f66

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
    (gramCertificates 5).wLower = 4 / 5 := rfl
end Besicovitch
