-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime.Oriented.ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:54:48.300353+00:00
-- url     : https://prove2.me/submissions/070dd711-30dd-4353-88c5-5cb911d6fadf

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ShortAtLevelPrime
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}
namespace GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime
namespace Oriented
theorem _root_.solution {T : Full D} {i : Fin 2} {π : 𝓞 D.host.E} (h : Oriented T i π) :
    π ≠ 0 ∧ T.Q.H.bar π ≠ 0 := by
  have hg : ((D.host.g i : ℕ) : 𝓞 D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.host.g_prime i).ne_zero
  rw [← h.1] at hg
  exact mul_ne_zero_iff.1 hg
end Oriented
end GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime
