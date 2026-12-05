-- Prove2me | solution 1 for GlobalTheory.PtEx.simpleSum_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:39:41.724685+00:00
-- url     : https://prove2.me/submissions/9b3e8560-e396-4216-b2a9-a358c1399a2c

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
theorem solution (a b : Fin (r + 1)) (x : E) :
    simpleSum (Matrix.single a b x) = if (b : ℕ) = a + 1 then x else 0 := by
  rw [simpleSum]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨a, by have := b.2; omega⟩ : Fin r) _ (by simp)]
    · rw [Matrix.single_apply, if_pos ⟨rfl, Fin.ext h⟩]
    · intro k _ hk
      rw [Matrix.single_apply, if_neg]
      rintro ⟨rfl, -⟩
      exact hk rfl
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [Matrix.single_apply, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h rfl
