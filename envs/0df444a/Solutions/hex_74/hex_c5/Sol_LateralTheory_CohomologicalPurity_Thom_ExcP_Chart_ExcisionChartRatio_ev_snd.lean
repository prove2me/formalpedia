-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio.ev_snd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:08:59.620497+00:00
-- url     : https://prove2.me/submissions/c05f30ff-a8a0-431d-8982-6f4fbdacbbeb

import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_c3.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_WeightedVectorLaurentEvalHomTOne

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
theorem _root_.solution {X Y : Spc} (n : SimplexCategoryᵒᵖ) (U : Scheme.{0}ᵒᵖ) (w : ((X ⨯ Y).obj n).obj U) :
    limit.π (pair X Y ⋙ ev n U) ⟨WalkingPair.right⟩ ((preservesLimitIso (ev n U) (pair X Y)).hom w) =
      ((prod.snd : X ⨯ Y ⟶ Y).app n).app U w := by
  have e := preservesLimitIso_hom_π (ev n U) (pair X Y) ⟨WalkingPair.right⟩
  exact ConcreteCategory.congr_hom e w
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.ExcisionChartRatio
