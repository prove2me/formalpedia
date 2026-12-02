-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_29
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:14:53.912503+00:00
-- url     : https://prove2.me/submissions/cea4cd51-b0a3-47fe-938c-24926419106e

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
    (gramCertificates 29).pLower = 13 / 20 := rfl
end Besicovitch
