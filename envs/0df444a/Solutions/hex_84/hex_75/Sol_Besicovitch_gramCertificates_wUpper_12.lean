-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:59.068068+00:00
-- url     : https://prove2.me/submissions/9c2bf69f-16df-4b1a-98b5-98dc00937c2d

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
    (gramCertificates 12).wUpper = 1 := rfl
end Besicovitch
