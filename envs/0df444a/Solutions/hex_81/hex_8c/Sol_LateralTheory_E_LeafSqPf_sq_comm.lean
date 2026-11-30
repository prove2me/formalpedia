-- Prove2me | solution 1 for LateralTheory.E.LeafSqPf.sq_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:55.751125+00:00
-- url     : https://prove2.me/submissions/1639405a-5820-40cc-9bc1-d3bc82b568b6

import Definitions.hex_0a.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_ConeExcision
import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafExcPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSqPf
namespace LateralTheory.E.LeafSqPf
theorem _root_.solution (R : Type) [CommRing R] {U E' E : Spc} (f : U ⟶ E) (g : E' ⟶ E) (n : ℤ) :
    ((chains R).map (pullback.snd f g)).f n ≫ ((chains R).map g).f n =
      ((chains R).map (pullback.fst f g)).f n ≫ ((chains R).map f).f n := by
  rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, ← Functor.map_comp, ← Functor.map_comp,
    pullback.condition]
end LateralTheory.E.LeafSqPf
