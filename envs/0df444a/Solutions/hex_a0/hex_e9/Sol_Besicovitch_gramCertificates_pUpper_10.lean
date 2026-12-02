-- Prove2me | solution 1 for Besicovitch.gramCertificates_pUpper_10
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:11:29.181592+00:00
-- url     : https://prove2.me/submissions/8826e209-ffa2-4026-9f5d-b2dcd41306db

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
    (gramCertificates 10).pUpper = 3 / 5 := rfl
end Besicovitch
