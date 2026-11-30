-- Prove2me | solution 1 for GlobalTheory.T.phi_pg_rank_zero_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:31:02.728706+00:00
-- url     : https://prove2.me/submissions/4c4225e0-3f5f-48ae-8916-09a245be392c

import Mathlib
import Definitions.hex_a3.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHolds
import Definitions.hex_11.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_PhiPG0
import Definitions.hex_3c.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiPgRankZeroHoldsStatement
import Theorems.hex_a4.hex_5c.Thm_GlobalTheory_CompanionTheory_MirLevi_phiPG0_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PhiPG0 k := by
  first | exact @GlobalTheory.CompanionTheory.MirLevi.phiPG0_holds | exact GlobalTheory.CompanionTheory.MirLevi.phiPG0_holds | (intros; apply GlobalTheory.CompanionTheory.MirLevi.phiPG0_holds <;> assumption)
end _root_.GlobalTheory.T
