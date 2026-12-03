-- Prove2me | solution 1 for LateralTheory.E.ChasePf.pp_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:31:52.763194+00:00
-- url     : https://prove2.me/submissions/8af46c84-2717-4b2e-8e81-df903eb9d634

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
theorem _root_.solution {R : Type} [CommRing R] {F : Shv R} {n : ℤ} {A : Scheme.{0}} {f : A ⟶ A} (hf : f = 𝟙 A)
    (y : H R (sch.obj A) F n) : pull R (sch.map f) F n y = y := by
  rw [hf, CategoryTheory.Functor.map_id, pull_id]
end LateralTheory.E.ChasePf
