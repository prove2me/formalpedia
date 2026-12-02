-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_7
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:45.97999+00:00
-- url     : https://prove2.me/submissions/ec0bf817-a736-4fdd-b137-ea9ee3f7ab2a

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
    (gramCertificates 7).pUpper = 3 / 5 := rfl
end Besicovitch
