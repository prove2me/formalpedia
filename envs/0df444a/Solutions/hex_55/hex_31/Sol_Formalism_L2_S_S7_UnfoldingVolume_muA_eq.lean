-- Prove2me | solution 1 for Formalism.L2.S.S7.UnfoldingVolume.muA_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:28:02.108348+00:00
-- url     : https://prove2.me/submissions/80a751df-4b1a-4e29-8b90-fe711995e5c3

import Mathlib
import Definitions.hex_48.hex_0f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GaugeVolumeBound
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RrgCountableField
import Definitions.hex_03.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FundamentalDomainTransfer_IsFundamentalDomainOfIsFundDom
import Definitions.hex_e1.hex_d8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_ConstructionD
import Definitions.hex_5d.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_DensRat
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_c7.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_UnfoldingVolume
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates Formalism.MainNotions.FundamentalDomainUnfolding
open scoped ENNReal Pointwise Classical
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.UnfoldingVolume
variable (I : AutInst)
namespace Formalism.L2.S.S7.UnfoldingVolume
theorem _root_.solution (μf : Measure I.Gf) [SigmaFinite μf] : I.muA μf = (muInf I).prod μf := rfl
end Formalism.L2.S.S7.UnfoldingVolume
