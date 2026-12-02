-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:57.859096+00:00
-- url     : https://prove2.me/submissions/80b6dd89-eca7-4cd3-92e0-8f6f05559f69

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
    (gramCertificates 23).wUpper = 1 := rfl
end Besicovitch
