-- Prove2me | solution 2 for GlobalTheory.CrysFromGTwo.crys_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:39.462266+00:00
-- url     : https://prove2.me/submissions/0d8f3d48-ccd8-42e5-b0eb-8d03515bbe21

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_95.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_DecompositionData
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsConstituentOfIsBlockSum
import Definitions.hex_9e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInclusion
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_27.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefficientExtensionDecomposition
import Theorems.hex_85.hex_03.Thm_GlobalTheory_CrysFromGTwo_matRep_twistM
import Theorems.hex_81.hex_62.Thm_GlobalTheory_CrysFromGTwo_twist_mat
import Theorems.hex_c3.hex_1b.Thm_Formalism_MainNotions_N_locC_rTwO


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory GlobalTheory.CrysFromGTwo
namespace GlobalTheory.CrysFromGTwo
theorem _root_.solution (D : D7) (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
    (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw)
    (x : D.nd.X i) (hχ : IsCrys (Br.PD D.loc D.nbr i w hw) (Formalism.WeaklyAdmissibleFiltrations.charRep (TruncatedSeriesCountingIdentities.chi1C C)⁻¹))
    (h : IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rO D.nd i r x)))) :
    IsCrys (Br.PD D.loc D.nbr i w hw) (matRep (TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i r x))) := by
  have := D.nd.lPrime i
  have ht : IsTwistRep (TruncatedSeriesCountingIdentities.chi1C C)⁻¹ (matRep (TruncatedSeriesCountingIdentities.locC C (rO D.nd i r x)))
      (matRep (TruncatedSeriesCountingIdentities.locC C (rTwO D.nd i r x))) := by
    refine ⟨LinearEquiv.refl _ _, fun g v => ?_⟩
    rw [locC_rTwO]
    exact matRep_twistM _ _ g v
  exact twist_mat (D.nd.l i) (D.loc _) (D.locA _) (D.locT _) (D.nbr i w hw).Kw C.LL _ _ _ ht hχ h
end GlobalTheory.CrysFromGTwo
