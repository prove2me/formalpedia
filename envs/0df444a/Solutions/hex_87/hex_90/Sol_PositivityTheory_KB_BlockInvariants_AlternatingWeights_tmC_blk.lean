-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.tmC_blk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:24.954444+00:00
-- url     : https://prove2.me/submissions/78144088-69e8-4de9-8343-1ed7b25d4bdb

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
import Theorems.hex_c8.hex_2f.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_pos
import Theorems.hex_ca.hex_40.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_tmC_neg
import Theorems.hex_40.hex_e8.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_mat_blkL
import Theorems.hex_5a.hex_68.Thm_PositivityTheory_KB_BlockInvariants_AlternatingWeights_card_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.BlockInvariants.AlternatingWeights
theorem _root_.solution {d n q : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → InfinitePlace L) (Y : Fin q → HS L n) :
    tmC (N := d * n) σ w (fun i => blkL d n (Y i)) = ((d ^ ncyc σ : ℕ) : ℂ) * tmC σ w Y := by
  classical
  by_cases hw : ∀ i, w (σ i) = w i
  · rw [tmC_pos hw, tmC_pos hw, ← card_inv d q σ]
    simp only [mat_blkL]
    set A : Fin q → Matrix (Fin n) (Fin n) ℂ := fun i => mat (Y i) (w i)
    let E : (Fin q → Fin d) × (Fin q → Fin n) ≃ (Fin q → Fin (d * n)) :=
      (Equiv.arrowProdEquivProdArrow (Fin q) (fun _ => Fin d) (fun _ => Fin n)).symm.trans
        (Equiv.arrowCongr (Equiv.refl _) finProdFinEquiv)
    have hE : ∀ p, E p = fun i => finProdFinEquiv (p.1 i, p.2 i) := fun p => rfl
    rw [← Fintype.sum_equiv E (fun p => ∏ i, (Matrix.reindex finProdFinEquiv finProdFinEquiv
        ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ A i)) (E p i) (E p (σ i))) _ (fun p => rfl)]
    have hA : ∀ p : (Fin q → Fin d) × (Fin q → Fin n),
        ∏ i, (Matrix.reindex finProdFinEquiv finProdFinEquiv
          ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ A i)) (E p i) (E p (σ i)) =
        (∏ i, if p.1 i = p.1 (σ i) then (1 : ℂ) else 0) * ∏ i, A i (p.2 i) (p.2 (σ i)) := by
      intro p
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [hE, reindex_apply, kroneckerMap_apply, one_apply]
    simp only [hA]
    rw [Fintype.sum_prod_type]
    dsimp only
    calc _ = (∑ x : Fin q → Fin d, ∏ i, if x i = x (σ i) then (1 : ℂ) else 0) *
          ∑ y : Fin q → Fin n, ∏ i, A i (y i) (y (σ i)) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = _ := by
        congr 1
        rw [Fintype.card_subtype]
        simp [Finset.prod_boole, Finset.sum_boole]
  · rw [tmC_neg hw, tmC_neg hw, mul_zero]
end PositivityTheory.KB.BlockInvariants.AlternatingWeights
