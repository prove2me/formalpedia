-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_19
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:08.929491+00:00
-- url     : https://prove2.me/submissions/c4b175a0-0027-4ed3-8169-48571b26a71e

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
    (gramCertificates 19).pUpper = 3 / 4 := rfl
end Besicovitch
