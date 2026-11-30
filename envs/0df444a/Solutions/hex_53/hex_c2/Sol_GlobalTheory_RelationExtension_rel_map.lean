-- Prove2me | solution 1 for GlobalTheory.RelationExtension.rel_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:36:15.955626+00:00
-- url     : https://prove2.me/submissions/6b1c5d0d-0cb3-46a1-8c73-1b257af52ae8

import Mathlib
import Definitions.hex_62.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RelationExtension
variable {A E F : Type} [CommRing A] [CommRing E] [CommRing F]
namespace GlobalTheory.RelationExtension
theorem _root_.solution (ι : A →+* E) (f : A →+* F) (π P : A) (a : A) : Rel ι f π P (ι a) (f a) := ⟨a, 0, 0, by simp, by simp⟩
end GlobalTheory.RelationExtension
