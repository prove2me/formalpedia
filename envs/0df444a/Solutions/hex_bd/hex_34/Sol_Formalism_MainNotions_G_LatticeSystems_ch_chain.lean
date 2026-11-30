-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.ch_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:56:37.463508+00:00
-- url     : https://prove2.me/submissions/41c51c53-25d7-467c-8b9e-31b64d611802

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_7c.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_ch_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (VV : Finset (Fin G.P.nV)) (t : Fin G.P.nV → ℕ)
    (h : ∀ v ∈ VV, RestLocChain G v (t v)) :
    (∀ σ, ∀ v ∈ VV, latSys G t (Function.update σ v Slot.base) ≤ latSys G t (Function.update σ v Slot.ball)) ∧
    (∀ σ, ∀ v ∈ VV, latSys G t (Function.update σ v Slot.dual) ≤ latSys G t (Function.update σ v Slot.base)) ∧
    (∀ σ, ∀ v ∈ VV, ∀ x ∈ latSys G t (Function.update σ v Slot.ball),
      G.P.w ^ t v • x ∈ latSys G t (Function.update σ v Slot.base)) ∧
    (∀ σ, ∀ v ∈ VV, ∀ x ∈ latSys G t (Function.update σ v Slot.base),
      G.P.w ^ t v • x ∈ latSys G t (Function.update σ v Slot.dual)) := by
  refine ⟨fun σ v hv x hx => ?_, fun σ v hv x hx => ?_, fun σ v hv x hx => ?_, fun σ v hv x hx => ?_⟩
  · have := ch_step G t σ v Slot.base Slot.ball 1
      (fun Lv hLv z hz => by rw [one_smul]; exact (h v hv Lv hLv).1 hz) x hx
    rwa [one_smul] at this
  · have := ch_step G t σ v Slot.dual Slot.base 1
      (fun Lv hLv z hz => by rw [one_smul]; exact (h v hv Lv hLv).2.1 hz) x hx
    rwa [one_smul] at this
  · exact ch_step G t σ v Slot.ball Slot.base _ (fun Lv hLv => (h v hv Lv hLv).2.2.1) x hx
  · exact ch_step G t σ v Slot.base Slot.dual _ (fun Lv hLv => (h v hv Lv hLv).2.2.2) x hx
end Formalism.MainNotions.G.LatticeSystems
