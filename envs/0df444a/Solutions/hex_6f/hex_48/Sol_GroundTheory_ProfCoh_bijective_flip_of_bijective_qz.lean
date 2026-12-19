-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_flip_of_bijective_qz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:07:33.235931+00:00
-- url     : https://prove2.me/submissions/3d7e9f5c-26ac-4cc3-9dce-13603c59a6ff

import Mathlib
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {A B X Y C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup C]
namespace GroundTheory.ProfCoh
theorem _root_.solution [Finite X] [Finite Y] (β : X →+ Y →+ QZ)
    (hβ : Function.Bijective β) : Function.Bijective β.flip := by
  have hinj : Function.Injective β.flip := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
    by_contra hne
    obtain ⟨χ, hχ⟩ := QZ.exists_apply_ne_zero hne
    obtain ⟨x, rfl⟩ := hβ.2 χ
    exact hχ (DFunLike.congr_fun hy x)
  refine hinj.bijective_of_nat_card_le ?_
  rw [QZ.card_hom, ← QZ.card_hom (G := Y)]
  exact (Nat.card_congr (Equiv.ofBijective _ hβ)).le
end GroundTheory.ProfCoh
