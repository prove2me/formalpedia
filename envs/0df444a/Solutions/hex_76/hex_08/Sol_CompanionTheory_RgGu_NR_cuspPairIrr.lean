-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.cuspPairIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T01:31:06.977836+00:00
-- url     : https://prove2.me/submissions/512682e0-1bbb-44de-bd32-1244cc3ce475

import Definitions.hex_95.hex_a6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComapTwKer
import Definitions.hex_a8.hex_6a.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_DerFin
import Definitions.hex_ce.hex_fe.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_JacquetModuleThetaTwist
import Definitions.hex_c6.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_NontrivialOfIsIrreducible
import Definitions.hex_a1.hex_aa.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPair
import Mathlib
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
import Definitions.hex_df.hex_c9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPairIrr
import Theorems.hex_61.hex_5b.Thm_CompanionTheory_RgGu_NR_nuPair
import Theorems.hex_9f.hex_40.Thm_CompanionTheory_RgGu_NR_cuspPairIrr_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace CompanionTheory.RgGu.NR
theorem _root_.solution : GlobalTheory.BZSeg.CuspPairIrr k := cuspPairIrr_of k (nuPair k)
end CompanionTheory.RgGu.NR
