-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.of_incl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:29.07182+00:00
-- url     : https://prove2.me/submissions/91e05d20-ff57-4fa6-9278-af8fba3f6e8c

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution (j : Std R K) (a : (incl R K).obj j) :
    of ((incl R K).obj j) a = (colimit.ι (incl R K ⋙ diagram R K) j).hom a := by
  have h := Functor.Final.extendCocone_obj_ι_app' (colimit.cocone (incl R K ⋙ diagram R K))
    (𝟙 ((incl R K).obj j))
  change ((Functor.Final.extendCocone.obj (colimit.cocone (incl R K ⋙ diagram R K))).ι.app
    ((incl R K).obj j)).hom a = _
  rw [h]
  rfl
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
