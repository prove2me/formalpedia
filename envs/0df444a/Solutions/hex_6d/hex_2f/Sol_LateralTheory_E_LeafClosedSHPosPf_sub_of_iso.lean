-- Prove2me | solution 1 for LateralTheory.E.LeafClosedSHPosPf.sub_of_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:59:23.797144+00:00
-- url     : https://prove2.me/submissions/0f976acf-160c-42d6-bfa2-5a4e832d5a96

import Definitions.hex_29.hex_17.Def_Development_EtaleCohomology_EtaleSheaves_LeafVanBPf
import Definitions.hex_d3.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedSHPosPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite Polynomial IsLocalRing GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedSHPosPf
namespace LateralTheory.E.LeafClosedSHPosPf
theorem _root_.solution {X Y : Scheme.{0}} (e : X ≅ Y) (R : Type) [CommRing R] (F : Shv R) (n : ℤ)
    (h : Subsingleton (H R (sch.obj Y) F n)) : Subsingleton (H R (sch.obj X) F n) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : H R (sch.obj X) F n,
      z = pull R (sch.map e.hom) F n (pull R (sch.map e.inv) F n z) := by
    intro z
    rw [← pull_comp, ← CategoryTheory.Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id, pull_id]
  rw [key x, key y, Subsingleton.elim (pull R (sch.map e.inv) F n x) (pull R (sch.map e.inv) F n y)]
end LateralTheory.E.LeafClosedSHPosPf
