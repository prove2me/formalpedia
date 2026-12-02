-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_22
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:13:39.180083+00:00
-- url     : https://prove2.me/submissions/9ad366ac-a79c-464b-847c-b4b42617b675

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
    (gramCertificates 22).pUpper = 4 / 5 := rfl
end Besicovitch
