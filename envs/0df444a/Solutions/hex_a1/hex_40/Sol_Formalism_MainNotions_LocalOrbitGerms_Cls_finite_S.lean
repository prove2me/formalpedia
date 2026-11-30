-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Cls.finite_S
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:17:45.131607+00:00
-- url     : https://prove2.me/submissions/0c419f7d-0598-40d8-aa2d-3e4fe8a9f4e1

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
import Theorems.hex_cd.hex_cc.Thm_Formalism_FourierDecayAlt_P_FiniteClassesPositiveSums_finite_classes
import Theorems.hex_a6.hex_ec.Thm_Formalism_FourierDecayAlt_P_MeanPositiveSemidefinite_finite_classes
import Theorems.hex_11.hex_a1.Thm_Formalism_MainNotions_LocalModelPeriodLattices_finite_classes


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
theorem _root_.solution (M : Model F E) (hOK : M.OK) (m : ℕ) (d : E) (hd : IsUnit d) :
    {c : M.Cls m | ∃ ZZ : M.Mat (m + 1), ((ZZ.Z.det : M.R) : E) = d ∧
      Quotient.mk (M.isoSetoid m) ZZ = c}.Finite := by
  by_cases h : d ∈ M.R
  · refine (finite_classes M hOK m ⟨d, h⟩ hd).subset ?_
    rintro c ⟨ZZ, h1, h2⟩
    exact ⟨ZZ, Subtype.ext h1, h2⟩
  · refine Set.finite_empty.subset ?_
    rintro c ⟨ZZ, h1, -⟩
    exact absurd (h1 ▸ ZZ.Z.det.2) h
end Formalism.MainNotions.LocalOrbitGerms.Cls
