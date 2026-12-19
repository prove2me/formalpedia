-- Prove2me | solution 1 for CompanionTheory.RgGu.NR.nuPair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:52:51.935942+00:00
-- url     : https://prove2.me/submissions/ebffc45e-7d25-402e-8ba0-8c4b6b45a00b

import Definitions.hex_95.hex_a6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ComapTwKer
import Definitions.hex_a8.hex_6a.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_DerFin
import Definitions.hex_ce.hex_fe.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_JacquetModuleThetaTwist
import Definitions.hex_c6.hex_75.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_NontrivialOfIsIrreducible
import Definitions.hex_a1.hex_aa.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPair
import Mathlib
import Definitions.hex_aa.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeJacquetHoldsStatement
import Definitions.hex_df.hex_c9.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_CuspPairIrr
import Theorems.hex_f3.hex_c2.Thm_CompanionTheory_RgGu_NR_derEquiv
import Theorems.hex_93.hex_84.Thm_CompanionTheory_RgGu_NR_derFin_of
import Theorems.hex_db.hex_33.Thm_CompanionTheory_RgGu_NR_jmTheta
import Theorems.hex_3d.hex_62.Thm_CompanionTheory_RgGu_NR_nuPair_of
import Theorems.hex_53.hex_2d.Thm_GlobalTheory_CompanionTheory_BZCuspPair_irrAdm
import Theorems.hex_f4.hex_f2.Thm_GlobalTheory_T_derivative_jacquet_holds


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
theorem _root_.solution : GlobalTheory.BZSeg.NuPair k :=
  nuPair_of k (GlobalTheory.T.derivative_jacquet_holds k GlobalTheory.CompanionTheory.BZCuspPair.irrAdm) (jmTheta k) (derFin_of k (derEquiv k))
end CompanionTheory.RgGu.NR
