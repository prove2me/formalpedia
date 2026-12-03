-- Prove2me | solution 1 for LateralTheory.E.ChasePf.pp_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:31:50.899773+00:00
-- url     : https://prove2.me/submissions/e9f37c81-7040-415d-b61f-45d3922d94d9

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_c1.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ChasePf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ContPf LateralTheory.E.StepSPf
open LateralTheory LateralTheory.E LateralTheory.E.ChasePf
namespace LateralTheory.E.ChasePf
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {n : ℤ} {A B C : Scheme.{0}} {f : A ⟶ B} {g : B ⟶ C}
    {h : A ⟶ C} (hfg : f ≫ g = h) (y : H R (sch.obj C) F n) :
    pull R (sch.map f) F n (pull R (sch.map g) F n y) = pull R (sch.map h) F n y := by
  rw [← pull_comp, ← Functor.map_comp, hfg]
end LateralTheory.E.ChasePf
