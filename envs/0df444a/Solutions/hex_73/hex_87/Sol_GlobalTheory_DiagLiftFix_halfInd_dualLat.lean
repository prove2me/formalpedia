-- Prove2me | solution 1 for GlobalTheory.DiagLiftFix.halfInd_dualLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:43:15.727482+00:00
-- url     : https://prove2.me/submissions/8e28e3a8-bb6c-4668-ab17-05ce665b269a

import Mathlib
import Definitions.hex_04.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_DiagonalPaddingLift
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepThetaDatumHalfEqSmul
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_4d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedHomLatticeIffFrameStabiliserAction
import Definitions.hex_5b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReduction
import Definitions.hex_4d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TypePlacesLocalDatumBlockTriangularLaw
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_0d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharTrivialOnIdempotentIntegralUnits
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_e8.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PadOneMemSecondBlockTriangular
import Theorems.hex_8a.hex_3c.Thm_GlobalTheory_DiagLiftFix_mem_dualLat_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.DiagLiftFix
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.SplitHecke
variable {D : D7} {S T : HSp D}
variable {ψ : AddChar (AF D.host.F) ℂ} {a : AE D} {Λ : AddSubgroup (WO S T)}
namespace GlobalTheory.DiagLiftFix
theorem _root_.solution (hc : a * cA D a = 0) : halfInd a (dualLat ψ a Λ) = halfInd a Λ := by
  unfold halfInd
  funext t
  by_cases ht : IsHalf a t
  · have e := mem_dualLat_half (ψ := ψ) (Λ := Λ) hc ht
    by_cases h : t ∈ Λ
    · rw [if_pos ⟨e.2 h, ht⟩, if_pos ⟨h, ht⟩]
    · rw [if_neg (fun h' => h (e.1 h'.1)), if_neg (fun h' => h h'.1)]
  · rw [if_neg (fun h' => ht h'.2), if_neg (fun h' => ht h'.2)]
end GlobalTheory.DiagLiftFix
