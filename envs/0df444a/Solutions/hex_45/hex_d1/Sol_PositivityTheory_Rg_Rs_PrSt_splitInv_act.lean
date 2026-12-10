-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.PrSt.splitInv_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:20:51.798292+00:00
-- url     : https://prove2.me/submissions/1b0c2f7c-1729-4554-8d82-192e3b4ca4a4

import Definitions.hex_38.hex_cf.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PPrAut
import Definitions.hex_37.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_LintegralMulRight
import Definitions.hex_7f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormEqOwnRealLieSmoothing
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrowthOfTame
import Definitions.hex_0c.hex_99.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteLeOfClosureClasses
import Definitions.hex_37.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CasimirEigenOrthogonal
import Definitions.hex_00.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LieSkewAdjointMatrix
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_71.hex_a7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_IsStableSquareIntegrableForms
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrSt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
namespace PositivityTheory.Rg.Rs.PrSt
theorem _root_.solution (o : Op E N) {φ : Sm E N} (h : ∀ t g, φ.1 (splitCentre E N t * g) = φ.1 g) (t : ℝ)
    (g : GA E N) : (act o φ).1 (splitCentre E N t * g) = (act o φ).1 g := by
  cases o with
  | fin k =>
    change φ.1 (splitCentre E N t * g * finGL E N k) = φ.1 (g * finGL E N k)
    rw [mul_assoc, h]
  | cpt k =>
    change φ.1 (splitCentre E N t * g * infGL E N (Unitary.toUnits k)) = φ.1 (g * infGL E N (Unitary.toUnits k))
    rw [mul_assoc, h]
  | lie X =>
    change lieD X φ.1 (splitCentre E N t * g) = lieD X φ.1 g
    have e : chart φ.1 (splitCentre E N t * g) = chart φ.1 g := by
      funext x
      unfold chart
      split_ifs
      · rw [mul_assoc, h]
      · rfl
    unfold lieD
    rw [e]
end PositivityTheory.Rg.Rs.PrSt
