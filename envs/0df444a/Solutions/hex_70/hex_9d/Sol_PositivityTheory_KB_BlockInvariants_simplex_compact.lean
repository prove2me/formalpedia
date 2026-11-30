-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.simplex_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:31:23.191075+00:00
-- url     : https://prove2.me/submissions/fd19ea59-7542-40ec-8735-2f938df6f4ca

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact
import Theorems.hex_58.hex_48.Thm_PositivityTheory_KB_BlockInvariants_simplex_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
namespace PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem isClosed_nonneg_sum_le_one_simplex {q : ℕ} :
    IsClosed {t : Fin q → ℝ | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1} := by
  rw [simplex_eq]
  refine (isClosed_iInter fun j => ?_).inter ?_
  · exact isClosed_le continuous_const (continuous_apply j)
  · exact isClosed_le (continuous_finset_sum _ fun j _ => continuous_apply j) continuous_const
end PositivityTheory.KB.BlockInvariants
end
end

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution {q : ℕ} : IsCompact {t : Fin q → ℝ | (∀ j, 0 ≤ t j) ∧ ∑ j, t j ≤ 1} := by
  refine (isCompact_univ_pi fun _ : Fin q => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_nonneg_sum_le_one_simplex ?_
  rintro t ⟨h0, h1⟩ j -
  refine ⟨h0 j, le_trans ?_ h1⟩
  exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ j)
end PositivityTheory.KB.BlockInvariants
