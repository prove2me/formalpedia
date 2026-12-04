-- Prove2me | solution 1 for GlobalTheory.ThetaGLRank.rkSub_le_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:40:56.048011+00:00
-- url     : https://prove2.me/submissions/6250c38f-50b8-4e50-b869-d1799b5eb410

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe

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
theorem _root_.solution (ρ : ℕ) : rkSub k n m ρ ≤ SB (Matrix (Fin n) (Fin m) k) := fun _ h => h.1
end GlobalTheory.ThetaGLRank
