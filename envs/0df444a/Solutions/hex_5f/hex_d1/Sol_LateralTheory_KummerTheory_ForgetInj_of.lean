-- Prove2me | solution 1 for LateralTheory.KummerTheory.ForgetInj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:29:46.479123+00:00
-- url     : https://prove2.me/submissions/c7d2e424-3e13-4491-a178-af5d59e41d30

import Definitions.hex_85.hex_55.Def_Development_EtaleCohomology_KummerTheory_InjSlicePf
import Definitions.hex_b7.hex_1f.Def_Development_EtaleCohomology_KummerTheory_ForgetInjPf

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
open LateralTheory LateralTheory.KummerTheory
open LateralTheory.KummerTheory.ForgetInjPf
namespace LateralTheory.KummerTheory
theorem _root_.solution : ForgetInj := by
  intro R _ F _ S
  refine ⟨((Scheme.etaleTopology.overPullback (ModuleCat.{1} (ULift.{1} R)) S).obj F).2, ?_⟩
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (sheafZAdj (A := ModuleCat.{1} (ULift.{1} R)) Scheme.etaleTopology S)
  exact inferInstanceAs (Injective ((Scheme.etaleTopology.overPullback (ModuleCat.{1} (ULift.{1} R)) S).obj F))
end LateralTheory.KummerTheory
