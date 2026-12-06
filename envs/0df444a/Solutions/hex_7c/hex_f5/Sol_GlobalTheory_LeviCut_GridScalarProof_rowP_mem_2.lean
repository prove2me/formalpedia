-- Prove2me | solution 2 for GlobalTheory.LeviCut.GridScalarProof.rowP_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:46:29.837126+00:00
-- url     : https://prove2.me/submissions/c65ec95d-7c1c-4fe4-a13f-87ff86642b2a

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_9b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorGridScalarOfProjectorScalar
import Theorems.hex_f2.hex_78.Thm_GlobalTheory_LeviCut_GridScalarProof_listProd_mem
import Theorems.hex_25.hex_04.Thm_GlobalTheory_LeviCut_GridScalarProof_rootP_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridScalarProof
variable {V : Type} [AddCommGroup V] [Module ℚ V]
namespace GlobalTheory.LeviCut.GridScalarProof
theorem _root_.solution {N : ℕ} {e : ℕ → ℕ → Module.End ℚ V} {lam : ℕ → ℤ} {t : Finset ℕ} (he : GlRel N e)
    {i s n : ℕ} (hi : i < N) (hsn : s + n ≤ N) (hS : ∀ j, s ≤ j → j < s + n → (i ∈ t ↔ j ∈ t)) (K : ℕ) :
    ∀ U ∈ vanSub N e lam t, rowP (fun c d => adj (e c d)) K i s n U ∈ vanSub N e lam t := by
  unfold rowP
  apply listProd_mem
  intro f hf
  rw [List.mem_map] at hf
  obtain ⟨j, hj, rfl⟩ := hf
  rw [List.mem_range'_1] at hj
  exact rootP_mem he hi (by omega) (hS j hj.1 hj.2) K
end GlobalTheory.LeviCut.GridScalarProof
