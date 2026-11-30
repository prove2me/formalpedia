-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LbElem.TorComm.tor_comm_and_mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:02.473122+00:00
-- url     : https://prove2.me/submissions/81590aaa-d267-4d7f-9986-0a2c4405b20d

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_a8.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalTorusCommutative
import Theorems.hex_bb.hex_90.Thm_GlobalTheory_CompanionTheory_LbElem_TorComm_offDiag_of_mem
import Theorems.hex_bb.hex_a4.Thm_GlobalTheory_CompanionTheory_LbElem_TorComm_mem_of_offDiag
import Theorems.hex_ab.hex_f3.Thm_GlobalTheory_CompanionTheory_LbElem_TorComm_mul_comm_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LbElem GlobalTheory.CompanionTheory.LbElem.TorComm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.LbElem.TorComm
theorem _root_.solution : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], ∀ (N : ℕ),
    (∀ a ∈ PositivityTheory.Lbc.Tor k N, ∀ b ∈ PositivityTheory.Lbc.Tor k N, a * b = b * a) ∧
      ∀ x : GL (Fin N) k, x ∈ PositivityTheory.Lbc.Tor k N ↔
        ∀ i j : Fin N, i ≠ j → (x : Matrix (Fin N) (Fin N) k) i j = 0 := by
  intro k _ _ _ _ N
  exact ⟨fun a ha b hb => mul_comm_of_mem ha hb,
    fun x => ⟨fun hx i j hij => offDiag_of_mem hx hij, mem_of_offDiag x⟩⟩
end GlobalTheory.CompanionTheory.LbElem.TorComm
