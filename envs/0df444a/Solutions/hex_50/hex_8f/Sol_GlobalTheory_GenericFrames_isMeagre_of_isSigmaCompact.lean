-- Prove2me | solution 1 for GlobalTheory.GenericFrames.isMeagre_of_isSigmaCompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:06.944611+00:00
-- url     : https://prove2.me/submissions/47d6f0d3-af6e-4fe8-96b1-8a9f30bbe67c

import Mathlib
import Definitions.hex_33.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsOpenSameModel
import Definitions.hex_25.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodEqTriangularOrthonormal
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ImNegOfFramePeriodVector
import Definitions.hex_c2.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsHolomorphicPeriodsAdapted
import Definitions.hex_d8.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularFrameChangeOfTriangularPeriod
import Definitions.hex_54.hex_99.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsPeriodMulVec
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableFlagSpaceAtlasStatement
import Definitions.hex_f7.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsComponentOfModelChartsStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCountableHolomorphicFamiliesSmoothStatement
import Definitions.hex_3c.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PeriodCoordinatesFramesLiftTendstoStatement
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_09.hex_c4.Def_Formalism_LocalToGlobal_ProjectiveLattices_PetersonNormSubspace
import Definitions.hex_ad.hex_7e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompOrd
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_bc.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_OrthogonalFrameDomain
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Topology Filter ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.Reg
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.GenericFrames
namespace GlobalTheory.GenericFrames
theorem _root_.solution {X : Type} [TopologicalSpace X] [T2Space X] {s : Set X} (hs : IsSigmaCompact s)
    (hi : interior s = ∅) : IsMeagre s := by
  obtain ⟨K, hK, rfl⟩ := hs
  refine isMeagre_iUnion fun n => IsNowhereDense.isMeagre ?_
  rw [(hK n).isClosed.isNowhereDense_iff]
  exact Set.subset_eq_empty (interior_mono (Set.subset_iUnion K n)) hi
end GlobalTheory.GenericFrames
