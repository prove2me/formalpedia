-- Prove2me | solution 1 for Besicovitch.gramCertificates_pLower_5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:10:19.824823+00:00
-- url     : https://prove2.me/submissions/3cab854e-1e77-4d9a-9eea-2fbd1983f03f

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
    (gramCertificates 5).pLower = 967 / 2500 := rfl
end Besicovitch
