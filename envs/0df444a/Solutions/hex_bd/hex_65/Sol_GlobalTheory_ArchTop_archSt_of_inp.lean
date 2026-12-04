-- Prove2me | solution 1 for GlobalTheory.ArchTop.archSt_of_inp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:26:30.708487+00:00
-- url     : https://prove2.me/submissions/eb2e0ee6-28cc-496a-8cc6-34872454a20e

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
import Definitions.hex_b2.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeUnitNormSqNonneg
import Definitions.hex_23.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaJetClassSumArchimedeanBoundOfCmTheta
import Theorems.hex_25.hex_57.Thm_GlobalTheory_ArchNorm_norm_meanInf_posLog_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ArchTop
namespace GlobalTheory.ArchTop
theorem _root_.solution : (∀ D, Inp D) → ArchSt := by
  intro hI
  obtain ⟨C, hC, h⟩ := GlobalTheory.ArchNorm.norm_meanInf_posLog_le
  refine ⟨C, hC, ?_⟩
  intro D cc δ t0 Q hc ht hQ K _ _ _ σ ι N B L P P' zA zA' hN hB h1 hL hd hs hn i
  exact ⟨h D (hI D) cc δ t0 Q hc ht hQ K σ N B L (P i) (zA i) hN hB h1 hL hd (hs i).1 (hn i).1,
    h D (hI D) cc δ t0 Q hc ht hQ K σ N B L (P' i) (zA' i) hN hB h1 hL hd (hs i).2 (hn i).2⟩
end GlobalTheory.ArchTop
