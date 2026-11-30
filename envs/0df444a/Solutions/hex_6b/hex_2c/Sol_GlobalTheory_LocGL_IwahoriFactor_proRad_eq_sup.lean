-- Prove2me | solution 1 for GlobalTheory.LocGL.IwahoriFactor.proRad_eq_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:44:11.435127+00:00
-- url     : https://prove2.me/submissions/b106b523-e661-45a8-a1f9-d68749db6411

import Mathlib
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_LocGL_IwahoriFactor_exists_KOne_mul_jPlus
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_LocGL_jPlus_le_proRad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.IwahoriFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
namespace GlobalTheory.LocGL.IwahoriFactor
theorem _root_.solution (e : (Σ a, m a) ≃ n) : proRad k e = KOne k n ⊔ jPlus k e := by
  refine le_antisymm (fun g hg => ?_) (sup_le (KOne_le_proRad e) (jPlus_le_proRad e))
  obtain ⟨x, hx, u, hu, rfl⟩ := exists_KOne_mul_jPlus e hg
  exact Subgroup.mul_mem_sup hx hu
end GlobalTheory.LocGL.IwahoriFactor
