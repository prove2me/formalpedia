-- Prove2me | solution 1 for GlobalTheory.FinGL.RootExchange.edgeSum_conj_elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:34.353252+00:00
-- url     : https://prove2.me/submissions/3f322410-74bd-4f0b-80c1-a25e854b1581

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
import Theorems.hex_a2.hex_d2.Thm_GlobalTheory_FinGL_RootExchange_conj_elem
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FinGL_RootExchange_edgeSum_single
import Theorems.hex_6b.hex_67.Thm_GlobalTheory_FinGL_RootExchange_conj_elem_zero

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
theorem _root_.solution {ρ k : ℕ} {a c p q : Fin r} (ha : a.val = ρ) (hc : c.val = ρ + k + 1) (h : p ≠ q)
    (hs : (p.val = ρ ∧ ρ < q.val) ∨ (q.val = ρ + k + 1 ∧ p.val ≤ ρ + k)) (t : F) {g : GL (Fin r) F}
    (hg : g ∈ unip F r) :
    edgeSum (symEdge (ρ + 1) k) (g⁻¹ * elem h t * g) =
      ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) a p * t * (g : Matrix (Fin r) (Fin r) F) q c := by
  rw [edgeSum_single (p := a) (q := c) _ _ (Or.inr ⟨by omega, by omega⟩), conj_elem,
    Matrix.one_apply_ne (fun e => by rw [e] at ha; omega), zero_add]
  intro i j hij hne
  rw [Ne, Ne, Fin.ext_iff, Fin.ext_iff] at hne
  unfold symEdge at hij
  exact conj_elem_zero h t hg (by omega) (by omega)
end GlobalTheory.FinGL.RootExchange
