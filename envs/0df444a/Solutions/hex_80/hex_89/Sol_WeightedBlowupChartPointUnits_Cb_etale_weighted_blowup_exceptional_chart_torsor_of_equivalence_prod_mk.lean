-- Prove2me | solution 1 for WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence.prod_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:09:11.066148+00:00
-- url     : https://prove2.me/submissions/58ba3760-3ba0-44ce-a038-3797c16719d9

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
theorem _root_.solution {A B : Spc} {n : SimplexCategoryᵒᵖ} {T : Scheme.{0}ᵒᵖ} (a : (A.obj n).obj T) (b : (B.obj n).obj T) :
    ∃ w : ((A ⨯ B).obj n).obj T, ((prod.fst : A ⨯ B ⟶ A).app n).app T w = a ∧
      ((prod.snd : A ⨯ B ⟶ B).app n).app T w = b := by
  have hl := mapIsLimitOfPreservesOfIsLimit (evF n T) (prod.fst : A ⨯ B ⟶ A) prod.snd (prodIsProd A B)
  obtain ⟨l, h1, h2⟩ := BinaryFan.IsLimit.lift' hl (W := PUnit) (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b)
  exact ⟨l PUnit.unit, ConcreteCategory.congr_hom h1 PUnit.unit, ConcreteCategory.congr_hom h2 PUnit.unit⟩
end WeightedBlowupChartPointUnits.Cb.etale_weighted_blowup_exceptional_chart_torsor_of_equivalence
