-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.avg_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:48:18.922222+00:00
-- url     : https://prove2.me/submissions/3eaff5a7-e7c3-4281-9aea-bc840dfc7dbf

import Mathlib
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_06.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientAverageAddOfPeriodic
import Definitions.hex_b1.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgSubOfPer
import Definitions.hex_ea.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgIntervalIntegralSwap
import Definitions.hex_6f.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_ArchimedeanWhittakerDerivatives_AvgIntegralSwap
import Theorems.hex_66.hex_a7.Thm_GlobalTheory_CompanionTheory_CuspGeneric_avg_sub_of_per


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz
open GlobalTheory.CuspGeneric MeasureTheory
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G]
namespace PositivityTheory.Rg.Cz
theorem _root_.solution (Γ : AddSubgroup G) (hΓ : IsCoLat Γ) (Φ Φ' : G → ℂ) (h : Per Γ Φ) (h' : Per Γ Φ') :
    avg Γ (fun x => Φ x - Φ' x) = avg Γ Φ - avg Γ Φ' :=
  GlobalTheory.CompanionTheory.CuspGeneric.avg_sub_of_per Γ hΓ Φ Φ' h h'
end PositivityTheory.Rg.Cz
