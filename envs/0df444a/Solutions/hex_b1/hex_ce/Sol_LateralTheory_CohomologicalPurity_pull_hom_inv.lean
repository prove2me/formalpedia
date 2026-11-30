-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.pull_hom_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:23.105923+00:00
-- url     : https://prove2.me/submissions/a4e5d428-983f-4fee-b3bf-e7a6120cbfb3

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR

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
open LateralTheory LateralTheory.CohomologicalPurity
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (q : ℕ) (n i : ℤ) {X Y : Scheme.{0}} (e : X ≅ Y) (y : Ht q (sch.obj X) n i) :
    pull _ (sch.map e.hom) (tw q i) n (pull _ (sch.map e.inv) (tw q i) n y) = y := by
  rw [← pull_comp, ← Functor.map_comp, e.hom_inv_id, CategoryTheory.Functor.map_id, pull_id]
end LateralTheory.CohomologicalPurity
