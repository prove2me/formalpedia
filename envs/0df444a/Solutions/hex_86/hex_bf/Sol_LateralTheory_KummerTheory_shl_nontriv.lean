-- Prove2me | solution 1 for LateralTheory.KummerTheory.shl_nontriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:28:34.629919+00:00
-- url     : https://prove2.me/submissions/08a8c1d9-39d6-4e20-b787-9a103583294b

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_65.hex_e7.Def_Development_EtaleCohomology_KummerTheory_SHInsepLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open LateralTheory LateralTheory.KummerTheory
variable {κ K : Type} [Field κ] [Field K] [Algebra κ K]
namespace LateralTheory.KummerTheory
theorem _root_.solution (B : Type) [CommRing B] [Nontrivial B] [Algebra κ B] : Nontrivial (B ⊗[κ] K) :=
  TensorProduct.nontrivial_of_linearMap_injective_of_flat_right κ B K (Algebra.linearMap κ B)
    (algebraMap κ B).injective
end LateralTheory.KummerTheory
