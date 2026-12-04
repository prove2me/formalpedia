-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Gen.W.hasProd_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:10:35.864545+00:00
-- url     : https://prove2.me/submissions/0c4490fc-cda9-42ad-b1e1-8e0ceb3dcd79

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_7b.hex_65.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerHalf
import Definitions.hex_ff.hex_80.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_UnrPDifferentiable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gen PositivityTheory.SiegelWeilFormula.Gen.W
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw Filter
open scoped TensorProduct Matrix
namespace PositivityTheory.SiegelWeilFormula.Gen.W
theorem _root_.solution {α : Type} (f : α → ℂ) (S : Finset α) (D : ℂ)
    (h : HasProd (fun v : ↥((↑S : Set α)ᶜ) => f v) D) : HasProd f ((∏ v ∈ S, f v) * D) := by
  have ha : HasProd (fun v : ↥(↑S : Set α) => f v) (∏ v ∈ S, f v) := by
    convert hasProd_fintype (fun v : ↥(↑S : Set α) => f v) using 1
    exact (Finset.prod_coe_sort S f).symm
  exact ha.mul_compl h
end PositivityTheory.SiegelWeilFormula.Gen.W
