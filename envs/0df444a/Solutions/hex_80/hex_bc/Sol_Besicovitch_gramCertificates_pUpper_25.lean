-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_25
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:08.954138+00:00
-- url     : https://prove2.me/submissions/fcfc7aa6-e828-4b8a-a83e-021b2211cc6b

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
    (gramCertificates 25).pUpper = 9 / 10 := rfl
end Besicovitch
