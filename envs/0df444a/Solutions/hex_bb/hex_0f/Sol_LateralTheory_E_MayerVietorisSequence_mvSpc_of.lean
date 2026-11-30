-- Prove2me | solution 1 for LateralTheory.E.MayerVietorisSequence.mvSpc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:49:26.234846+00:00
-- url     : https://prove2.me/submissions/792361f2-67d7-4928-831e-8031ce6cbc42

import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Definitions.hex_04.hex_1c.Def_Development_EtaleCohomology_EtaleSheaves_MayerVietorisSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MayerVietorisSequence
namespace LateralTheory.E.MayerVietorisSequence
theorem _root_.solution (hE : SES) (hL : LES) : MVSpc := by
  intro _ R _ F
  obtain ⟨d, hex, hnat⟩ := hL R F
  refine ⟨fun f g h n => d _ _ _ _ (hE R f g h).choose (hE R f g h).choose_spec n, ?_, ?_⟩
  · intro U V E f g h n
    exact hex _ _ _ _ (hE R f g h).choose (hE R f g h).choose_spec n
  · intro U V E U' V' E' f g f' g' p u v hu hv h h' n c
    refine hnat _ _ _ _ _ _ _ _ _ _ _ _ ((chains R).map (pullback.map f g f' g' u v p hu hv)) ((chains R).map u)
      ((chains R).map v) ((chains R).map p) ?_ ?_ ?_ ?_ n c
    · rw [← Functor.map_comp, ← Functor.map_comp, pullback.lift_fst]
    · rw [← Functor.map_comp, ← Functor.map_comp, pullback.lift_snd]
    · rw [← Functor.map_comp, ← Functor.map_comp, hu]
    · rw [← Functor.map_comp, ← Functor.map_comp, hv]
end LateralTheory.E.MayerVietorisSequence
