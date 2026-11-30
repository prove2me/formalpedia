-- Prove2me | solution 1 for GlobalTheory.PsType.BlockTheta.prod_ev_nxt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:04.133066+00:00
-- url     : https://prove2.me/submissions/5ec8ebce-83b1-4694-92cd-721278a7fc54

import Mathlib
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_de.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeadingPrincipalMinorMulModConductorStatement
import Definitions.hex_c6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrincipalSeriesTypeCharacterBlockDiagonal
import Theorems.hex_05.hex_94.Thm_GlobalTheory_PsType_BlockTheta_ev_mul_char
import Theorems.hex_a6.hex_33.Thm_GlobalTheory_PsType_BlockTheta_ev_one_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType Matrix
noncomputable section
open GlobalTheory GlobalTheory.PsType GlobalTheory.PsType.BlockTheta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PsType.BlockTheta
theorem _root_.solution : ∀ (n : ℕ) (ψ : Fin n → kˣ →* ℂˣ) (x : k),
    ∏ m, ev (ψ m / nxt ψ m) x = ev (head ψ) x
  | 0, ψ, x => by simp [head, ev_one_char]
  | n + 1, ψ, x => by
    rw [Fin.prod_univ_succ]
    have h1 : ∀ j : Fin n, nxt ψ j.succ = nxt (fun i => ψ i.succ) j := by
      intro j; unfold nxt
      by_cases h : (j : ℕ) + 1 < n
      · rw [dif_pos (by simp [Fin.val_succ]; omega), dif_pos h]; congr 1
      · rw [dif_neg (by simp [Fin.val_succ]; omega), dif_neg h]
    have h2 : nxt ψ 0 = head (fun i : Fin n => ψ i.succ) := by
      unfold nxt head
      by_cases h : 0 < n
      · rw [dif_pos (by simp; omega), dif_pos h]; congr 1
      · rw [dif_neg (by simp; omega), dif_neg h]
    simp_rw [h1]
    rw [solution n, ← h2, ← ev_mul_char, div_mul_cancel]
    simp [head]
end GlobalTheory.PsType.BlockTheta
