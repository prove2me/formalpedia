-- Prove2me | solution 1 for P2M_PositivityTheory_KB_BlockInvariants_ComplexBlocks_fT__E_5cbe07a95ba7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:37:44.981001+00:00
-- url     : https://prove2.me/submissions/deef5c61-e8f6-4e3a-9ecd-e7516b4f1a6e

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_29.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_BlkConjTranspose
import Theorems.hex_de.hex_cc.Thm_PositivityTheory_KB_BlockInvariants_ComplexBlocks_blk_E

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open Classical
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants PositivityTheory.KB.BlockInvariants.ComplexBlocks
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.ComplexBlocks
theorem _root_.solution (A : Matrix (Fin q → Ix (InfinitePlace L) N) (Fin q → Ix (InfinitePlace L) N) ℂ)
    (I J : Fin q → Ix (InfinitePlace L) N) (hc : ∀ i, (I i).1 = (J i).1) :
    fT' A (fun i => blk (fun w => if w = (I i).1 then
      Matrix.of (fun a b => if a = (I i).2 ∧ b = (J i).2 then (1 : ℂ) else 0) else 0)) = A I J := by
  unfold fT'
  simp only [blk_E _ _ (hc _), Finset.prod_boole, Finset.mem_univ, true_imp_iff]
  have e : ∀ I' J' : Fin q → Ix (InfinitePlace L) N, (∀ i, I' i = I i ∧ J' i = J i) ↔ (I' = I ∧ J' = J) := by
    intro I' J'
    simp only [funext_iff, forall_and]
  simp only [e, ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single I (fun b _ hb => by simp [hb]) (by simp)]
  simp
end PositivityTheory.KB.BlockInvariants.ComplexBlocks
