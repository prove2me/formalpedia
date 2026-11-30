-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.card_lker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:57:04.308403+00:00
-- url     : https://prove2.me/submissions/866b2567-9a1b-4611-b5db-09f3a3d05e43

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (M : Matrix (Fin n) (Fin n) k) :
    Fintype.card k ^ (n - M.rank) = Nat.card {x : Fin n → k // x ᵥ* M = 0} := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (Mᵀ.mulVecLin)
  have h2 : Module.finrank k (LinearMap.range Mᵀ.mulVecLin) = M.rank := by
    rw [← Matrix.rank_transpose M]; rfl
  rw [h2, Module.finrank_fin_fun] at h1
  have h3 : n - M.rank = Module.finrank k (LinearMap.ker Mᵀ.mulVecLin) := by omega
  have h4 := Module.natCard_eq_pow_finrank (K := k) (V := LinearMap.ker Mᵀ.mulVecLin)
  rw [h3, ← Nat.card_eq_fintype_card, ← h4]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  simp [LinearMap.mem_ker, Matrix.mulVec_transpose]
end GlobalTheory.CompanionTheory.Jp.Pos
