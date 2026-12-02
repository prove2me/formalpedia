-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_18
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:54.576159+00:00
-- url     : https://prove2.me/submissions/eb087b26-6920-4a6d-891d-fb62ac724f15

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
    (gramCertificates 18).pUpper = 3 / 4 := rfl
end Besicovitch
