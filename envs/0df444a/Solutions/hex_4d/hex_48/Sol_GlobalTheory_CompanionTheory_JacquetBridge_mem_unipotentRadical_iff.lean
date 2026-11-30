-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JacquetBridge.mem_unipotentRadical_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:08:18.340042+00:00
-- url     : https://prove2.me/submissions/0aefd2ff-0fee-400f-a5d2-021ceb518783

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Theorems.hex_f0.hex_c2.Thm_GlobalTheory_CompanionTheory_JacquetBridge_mem_blockUpper_iff
import Theorems.hex_13.hex_87.Thm_GlobalTheory_JacquetBlocks_mem_unipRad_iff_blk
import Theorems.hex_09.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacquetBlocks
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.JacquetBridge
theorem _root_.solution (e : (Σ a, m a) ≃ Fin N) {β : Fin N → ℕ}
    (hβ : ∀ i j, β i < β j ↔ blk e i < blk e j) (g : GL (Fin N) k) :
    g ∈ GroundTheory.Automorphic.Parabolic.unipotentRadical k N β ↔ g ∈ unipRad k e := by
  rw [GroundTheory.Automorphic.Parabolic.mem_unipotentRadical, mem_unipRad_iff_blk, mem_blockUpper_iff e hβ]
  exact and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun j =>
    imp_congr_left (eq_iff_of_lt_iff hβ i j))
end GlobalTheory.CompanionTheory.JacquetBridge
