-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.snd_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:03:36.541019+00:00
-- url     : https://prove2.me/submissions/9d268aad-6b5a-4d6f-9e6a-e1b16b265ad0

import Definitions.hex_f4.hex_97.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCovPf
import Definitions.hex_8f.hex_02.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWLocPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution {A B : Spc} (n : SimplexCategoryᵒᵖ) {X Y : Scheme.{0}ᵒᵖ} (f : X ⟶ Y) (z : ((A ⨯ B).obj n).obj X) :
    ((prod.snd : A ⨯ B ⟶ B).app n).app Y (((A ⨯ B).obj n).map f z) =
      (B.obj n).map f (((prod.snd : A ⨯ B ⟶ B).app n).app X z) :=
  NatTrans.naturality_apply ((prod.snd : A ⨯ B ⟶ B).app n) f z
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
