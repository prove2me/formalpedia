-- Prove2me | solution 1 for NUS.liveLabels_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:18:48.568379+00:00
-- url     : https://prove2.me/submissions/2fa9b5d9-b20f-46a1-8fcf-d401420d8f49

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {n : ℕ} {V : Type*} (B : LiveBlocks n V) (a b : Fin n) :
    liveLabels B s(a, b) = (B.owner a).toList + (B.owner b).toList := rfl
end NUS
