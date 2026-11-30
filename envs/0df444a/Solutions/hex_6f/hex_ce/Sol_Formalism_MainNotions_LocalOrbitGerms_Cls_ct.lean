-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Cls.ct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:26:32.569872+00:00
-- url     : https://prove2.me/submissions/0d6a5e7e-6c16-4b2c-81d3-f5c23a913b85

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_07.hex_52.Thm_Formalism_MainNotions_LocalOrbitGerms_Cls_transferPt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.DoubleCosetMeasures Formalism.MainNotions.S.Loc Formalism.FourierDecayAlt Formalism.MainNotions.LocalModelPeriodLattices
open scoped ComplexConjugate
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Cls
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace Formalism.MainNotions.LocalOrbitGerms.Cls
theorem _root_.solution (hSC : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] (E : Type) [CommRing E]
      [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK →
      SecondCountableTopology E) (hG : UnipotentProductMeasureInvariant) (hD : OrbitParametrisationsAgree) : InvariantUnipotentMeasuresExist := by
  intro F _ _ _ E _ _ _ _ _ M hOK n w
  have := hSC F E M hOK
  have := hOK.borel
  have := hOK.haar.haar
  have := hOK.haar.sf
  exact transferPt hG hD M.mu M.R hOK.haar.volR w
end Formalism.MainNotions.LocalOrbitGerms.Cls
