-- Prove2me | solution 1 for GlobalTheory.CrysChiOne.cyc_locC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:28:26.190503+00:00
-- url     : https://prove2.me/submissions/3c419108-317a-4feb-bf42-bfc046f713c2

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_74.hex_eb.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CoefficientCompatibilityOf
import Definitions.hex_d7.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseFont
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_45.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TateDualMatrixRepContinuousCrystalline
import Definitions.hex_17.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfWachMonoidal
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockCharactersCrystallineOfRules
import Definitions.hex_9e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInclusion
import Definitions.hex_87.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocChiEpsUEqCycLL
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_fd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousTwistedDualRhoO
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionLocalAway
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_97.hex_f5.Thm_GlobalTheory_CycBridge_locChi_epsU
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
noncomputable section
open GlobalTheory GlobalTheory.CrysChiOne
variable {D : D7} {i : D.nd.Loc} {w : HeightOneSpectrum (𝓞 D.host.E)}
  {hw : w ∈ placesOver D.host.E (D.nd.l i)}
namespace GlobalTheory.CrysChiOne
theorem _root_.solution (C : TruncatedSeriesCountingIdentities.CoefExt D i w hw) (g : Br.G D.nbr i w hw) :
    ((cycLL (Br.PD D.loc D.nbr i w hw) ↥C.LL.1 g : (↥C.LL.1)ˣ) : ↥C.LL.1) =
      C.inc ((D.nbr i w hw).toLL ((epsU D.nd i (decS D.nd w (Br.iota D.nbr i w hw g)) : (D.nd.O i)ˣ) : D.nd.O i)) := by
  have h := congrArg (fun u : (Br.LL D.nbr i w hw)ˣ => C.inc (u : Br.LL D.nbr i w hw))
    (GlobalTheory.CycBridge.locChi_epsU D i w hw g)
  refine Eq.trans ?_ h.symm
  exact ((IntermediateField.inclusion C.le).commutes _).symm
end GlobalTheory.CrysChiOne
