-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.edgeSum_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:35.295128+00:00
-- url     : https://prove2.me/submissions/28dcfee9-8a3f-4838-ae8c-cfec6e85ad05

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
import Theorems.hex_7b.hex_59.Thm_GlobalTheory_FinGL_RootExchange_cyc_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.RootExchange
theorem _root_.solution {ρ k : ℕ} (h : ρ + k < r) {g g' : GL (Fin r) F}
    (e : ∀ i j, (g' : Matrix (Fin r) (Fin r) F) i j = (g : Matrix (Fin r) (Fin r) F) (cyc ρ k h i) (cyc ρ k h j)) :
    edgeSum (symEdge ρ k) g' = edgeSum (symEdge (ρ + 1) k) g := by
  unfold edgeSum
  refine Fintype.sum_equiv (cyc ρ k h) _ _ fun i => Fintype.sum_equiv (cyc ρ k h) _ _ fun j => ?_
  rw [e]
  refine if_congr ?_ rfl rfl
  unfold symEdge
  rw [cyc_val, cyc_val]
  split_ifs <;> omega
end GlobalTheory.FinGL.RootExchange
