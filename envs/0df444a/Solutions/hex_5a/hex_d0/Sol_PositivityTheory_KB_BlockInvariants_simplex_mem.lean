-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.simplex_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:30:35.849461+00:00
-- url     : https://prove2.me/submissions/040ca144-dfac-4be6-980c-402a8d3d9248

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_1a.hex_b2.Thm_PositivityTheory_KB_BlockInvariants_convex_pos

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} {y : Fin (q + 1) → HS L N} (hy : ∀ j, y j ∈ Pos L N) {t : Fin q → ℝ}
    (ht : (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1) : y 0 + ∑ j, t j • (y j.succ - y 0) ∈ Pos L N := by
  obtain ⟨h0, h1⟩ := ht
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin (q + 1))),
      0 ≤ (Fin.cons (1 - ∑ j, t j) t : Fin (q + 1) → ℝ) i := by
    intro i _
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [sub_nonneg] using h1
    · simpa using h0 j
  have key := convex_pos.sum_mem hw (by simp [Fin.sum_univ_succ]) (fun i _ => hy i)
  convert key using 1
  simp [Fin.sum_univ_succ, smul_sub, Finset.sum_sub_distrib, sub_smul, ← Finset.sum_smul]
  abel
end PositivityTheory.KB.BlockInvariants
