-- Prove2me | solution 1 for GlobalTheory.RowRepOcc.pointPar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:15:01.929866+00:00
-- url     : https://prove2.me/submissions/77c5f721-d40b-4368-932b-2318adc0f55f

import Mathlib
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_da.hex_20.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleOfTheorem
import Definitions.hex_ca.hex_eb.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SSAscent
import Definitions.hex_26.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointParOfTwist
import Definitions.hex_79.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistInvOfCharLawsMultOne
import Definitions.hex_7c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCharpolyCoeffOfMatrix
import Definitions.hex_1e.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IotaOQContinuousInjective
import Definitions.hex_bd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitPlaceGoodSignature
import Definitions.hex_ee.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalStrongMultiplicityOneOfAnalytic
import Theorems.hex_0a.hex_59.Thm_GlobalTheory_RowRepOcc_charLaws_of_tie
import Theorems.hex_ff.hex_52.Thm_GlobalTheory_RowRepOcc_cuspidalStrongMultiplicityOne_of_analytic
import Theorems.hex_9b.hex_92.Thm_GlobalTheory_RowRepOcc_etaShift
import Theorems.hex_45.hex_54.Thm_GlobalTheory_TypeLeaf_pointPar_of_twist
import Theorems.hex_8c.hex_86.Thm_GlobalTheory_TypeLeaf_twistInv_of_charLaws_multOne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.RowTie GlobalTheory.SplitRead
noncomputable section
open GlobalTheory GlobalTheory.RowRepOcc
namespace GlobalTheory.RowRepOcc
theorem _root_.solution (D : D7) (hT : Formalism.MainNotions.SumRepresentations.tie0 D) (h5 : Formalism.MainNotions.SumRepresentations.adm5 D) : GlobalTheory.TypeLeaf.PointPar D :=
  GlobalTheory.TypeLeaf.pointPar_of_twist D
    (GlobalTheory.TypeLeaf.twistInv_of_charLaws_multOne D (charLaws_of_tie D hT) (cuspidalStrongMultiplicityOne_of_analytic D h5))
    hT.2.1.1.1 (etaShift D hT)
end GlobalTheory.RowRepOcc
