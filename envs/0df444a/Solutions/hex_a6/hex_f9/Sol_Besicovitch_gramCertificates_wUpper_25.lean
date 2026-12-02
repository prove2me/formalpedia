-- Prove2me | solution 1 for Besicovitch.gramCertificates_wUpper_25
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:12.89116+00:00
-- url     : https://prove2.me/submissions/889cd18d-ae5d-4910-8ada-d60cce2536a4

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
    (gramCertificates 25).wUpper = 1 := rfl
end Besicovitch
