-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.mem_levi_iff_leviEquivPi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:33:39.881921+00:00
-- url     : https://prove2.me/submissions/1f28d8a6-2eb1-40b4-a3a0-e7d3052300c9

import Mathlib
import Definitions.hex_67.hex_a9.Def_GroundTheory_AutomorphicForms_LeviCartan
import Definitions.hex_f9.hex_82.Def_GroundTheory_AutomorphicForms_LeviStagesInduction
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Theorems.hex_57.hex_4d.Thm_GroundTheory_Automorphic_Parabolic_mem_blockUpper_iff_leviEquivPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal Topology
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] (β : Fin n → α)
variable {β}
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution {α' : Type*} [LinearOrder α'] (γ : Fin n → α')
    (m : levi F n β) :
    (m : GL (Fin n) F) ∈ levi F n γ ↔
      ∀ a, leviEquivPi F β m a ∈ levi F (blockSize β a) (restrictFun β γ a) := by
  show (m : GL (Fin n) F) ∈ blockUpper F n γ ⊓ blockUpper F n (OrderDual.toDual ∘ γ) ↔ _
  rw [Subgroup.mem_inf, mem_blockUpper_iff_leviEquivPi, mem_blockUpper_iff_leviEquivPi]
  exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
end GroundTheory.Automorphic.Parabolic
