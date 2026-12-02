-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_15
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:12:25.161154+00:00
-- url     : https://prove2.me/submissions/c35765b9-e0c8-48e4-a031-be40610de667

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
    (gramCertificates 15).pLower = 3 / 5 := rfl
end Besicovitch
