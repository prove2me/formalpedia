-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.isPullback_of_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:08:31.311146+00:00
-- url     : https://prove2.me/submissions/0a033bd6-2a99-42e5-b75c-4129c964c69f

import Definitions.hex_55.hex_62.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCokIsoPf
import Definitions.hex_df.hex_7c.Def_Development_EtaleCohomology_CohomologicalPurity_IsPullbackOfApp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution {J C : Type*} [Category J] [Category C] {A B X Y : J ⥤ C}
    {t : A ⟶ B} {l : A ⟶ X} {r : B ⟶ Y} {b : X ⟶ Y} (w : t ≫ r = l ≫ b)
    (h : ∀ j, IsPullback (t.app j) (l.app j) (r.app j) (b.app j)) : IsPullback t l r b :=
  IsPullback.of_isLimit' ⟨w⟩ (evaluationJointlyReflectsLimits _ fun j =>
    (isLimitMapConePullbackConeEquiv ((evaluation J C).obj j) w).symm (h j).isLimit)
end LateralTheory.CohomologicalPurity.Thom.ExcSp
