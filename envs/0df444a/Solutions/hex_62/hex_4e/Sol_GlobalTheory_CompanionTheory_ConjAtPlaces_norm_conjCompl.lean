-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConjAtPlaces.norm_conjCompl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:00.577388+00:00
-- url     : https://prove2.me/submissions/a7a1793a-7ec5-4012-965d-cb38bae651e8

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_6e.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIrreducibleFixed
import Definitions.hex_b1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedFactorEqProductAbove
import Definitions.hex_6c.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjugatePlacesFacts
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ef.hex_59.Thm_GlobalTheory_UnrEuler_ConjFac_absNorm_conjSrc
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConjAtPlaces
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
variable {E}
namespace GlobalTheory.CompanionTheory.ConjAtPlaces
theorem _root_.solution (w : HeightOneSpectrum (𝓞 E)) (y : (conjPerm E w).adicCompletion E) :
    ‖conjCompl w y‖ = ‖y‖ := by
  have key : ∀ (a b : NNReal) (ha : a ≠ 0) (hb : b ≠ 0), a = b → ∀ z,
      WithZeroMulInt.toNNReal ha z = WithZeroMulInt.toNNReal hb z := by
    rintro a _ ha hb rfl z
    rfl
  have hv : Valued.v (conjCompl w y) = Valued.v y := (conjLoc_spec (cc E) w).2.2 y
  have hN : (Ideal.absNorm w.asIdeal : NNReal) = Ideal.absNorm (conjPerm E w).asIdeal := by
    rw [show Ideal.absNorm (conjPerm E w).asIdeal = Ideal.absNorm w.asIdeal from
      GlobalTheory.UnrEuler.ConjFac.absNorm_conjSrc (cc E) w]
  rw [FinitePlace.norm_def, FinitePlace.norm_def, hv, key _ _ _ _ hN]
end GlobalTheory.CompanionTheory.ConjAtPlaces
