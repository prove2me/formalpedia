-- Prove2me | solution 1 for GlobalTheory.ThetaGLRank.rkSub_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T17:17:58.107673+00:00
-- url     : https://prove2.me/submissions/5d073266-0266-4035-8ee8-aeb19f868cd4

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Theorems.hex_88.hex_d8.Thm_GlobalTheory_ThetaGLRank_rkSub_le_SB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SplitWeil GlobalTheory.ThetaGLSub
open GlobalTheory GlobalTheory.ThetaGLRank
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n m : ℕ}
namespace GlobalTheory.ThetaGLRank
theorem _root_.solution : rkSub k n m 0 = SB (Matrix (Fin n) (Fin m) k) :=
  le_antisymm (rkSub_le_SB 0) fun _ h => ⟨h, fun _ hx => absurd hx (Nat.not_lt_zero _)⟩
end GlobalTheory.ThetaGLRank
