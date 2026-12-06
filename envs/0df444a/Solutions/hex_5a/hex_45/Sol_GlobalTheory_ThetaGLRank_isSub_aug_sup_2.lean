-- Prove2me | solution 2 for GlobalTheory.ThetaGLRank.isSub_aug_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:21:21.965918+00:00
-- url     : https://prove2.me/submissions/c99c7fa3-427c-4ae4-80d7-a5da24b86909

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ad.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSubAug
import Definitions.hex_b7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RkSubSuccLe
import Theorems.hex_88.hex_d8.Thm_GlobalTheory_ThetaGLRank_rkSub_le_SB
import Theorems.hex_93.hex_a0.Thm_GlobalTheory_ThetaGLRank_om_mem_rkSub
import Theorems.hex_8b.hex_e0.Thm_GlobalTheory_ThetaGLSub_aug_le_SB
import Theorems.hex_1d.hex_88.Thm_GlobalTheory_ThetaGLSub_isSub_aug
import Theorems.hex_48.hex_9b.Thm_GlobalTheory_ThetaGLSub_om_add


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
theorem _root_.solution (χ : GL (Fin n) k →* ℂˣ) (ρ : ℕ) : IsSub χ (aug m χ ⊔ rkSub k n m ρ) := by
  refine ⟨le_sup_left, sup_le (aug_le_SB χ) (rkSub_le_SB ρ), fun g Φ hΦ => ?_⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hΦ
  rw [om_add]
  exact Submodule.add_mem_sup ((isSub_aug χ).2.2 g y hy) (om_mem_rkSub ρ g hz)
end GlobalTheory.ThetaGLRank
