-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.prh_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:09:48.112958+00:00
-- url     : https://prove2.me/submissions/1ecc89eb-f179-4b05-a9c7-3e6329a0c498

import Mathlib
import Definitions.hex_2a.hex_fb.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWEqvLPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Definitions.hex_15.hex_86.Def_Development_EtaleCohomology_KummerExtensions_EtaleWeightedBlowupExceptionalChartTorsorOfEquiv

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
open LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
open WeightedBlowupChartPointUnits WeightedBlowupChartPointUnits.Cb WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
variable {d : ℕ} {R : Type} [CommRing R]
namespace WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
theorem _root_.solution {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (b : ((PR (d + 1) 1 R).obj n).obj T) :
    ((prod.fst : PR (d + 1) 0 R ⟶ _).app n).app T (((pr d R).hom.app n).app T b) =
      ((Pj.incl (d + 1)).app n).app T (((prod.fst : PR (d + 1) 1 R ⟶ Pj (d + 1) 1).app n).app T b) := by
  have e2 : (pr d R).hom ≫ (prod.fst : PR (d + 1) 0 R ⟶ _) = prod.fst ≫ Pj.incl (d + 1) := prod.map_fst _ _
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app e2 n) T) b
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
