-- Prove2me | solution 1 for LateralTheory.KummerTheory.DeltaPf.mono_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:28:09.175737+00:00
-- url     : https://prove2.me/submissions/4ad17b11-3fe3-4d33-b510-8ae61d58c866

import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
import Definitions.hex_91.hex_18.Def_Development_EtaleCohomology_KummerTheory_DeltaPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DeltaPf
open LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut
variable {R : Type} [CommRing R]
namespace LateralTheory.KummerTheory.DeltaPf
theorem _root_.solution {W U V X : Scheme.{0}} {a : W ⟶ U} {b : W ⟶ V} {f : U ⟶ X} {g : V ⟶ X}
    (h : IsMV a b f g) : Mono a := by
  obtain ⟨_, hg, hp, _⟩ := h
  haveI := hg
  refine ⟨fun x y e => hp.hom_ext e ?_⟩
  rw [← cancel_mono g, Category.assoc, Category.assoc, ← hp.w, reassoc_of% e]
end LateralTheory.KummerTheory.DeltaPf
