-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:09:48.013162+00:00
-- url     : https://prove2.me/submissions/1f5c545e-c3db-413e-9b05-8b8e6a23cdb2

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
    (gramCertificates 1).wUpper = 3 / 5 := rfl
end Besicovitch
