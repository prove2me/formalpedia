-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_26
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:25.149239+00:00
-- url     : https://prove2.me/submissions/7c638e30-317f-4c95-97e9-4176c80c72c7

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
    (gramCertificates 26).pUpper = 1 := rfl
end Besicovitch
