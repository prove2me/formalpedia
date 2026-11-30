-- Prove2me | solution 1 for PositivityTheory.KB.SpectralGap.WordTransvectionCongruences.sl_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:28:51.340983+00:00
-- url     : https://prove2.me/submissions/c803e34d-14aa-411a-b540-19147fdb42e8

import Mathlib
import Definitions.hex_ad.hex_04.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ArithmeticGapBounds_PDensG
import Theorems.hex_aa.hex_1b.Thm_PositivityTheory_KB_SpectralGap_WordTransvectionCongruences_diagonal_decomposition_transvections

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SpectralGap PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
open Matrix
namespace PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
theorem _root_.solution {ι F : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] [Field F]
    (S : Subgroup (SpecialLinearGroup ι F))
    (h : ∀ (i j : ι) (hij : i ≠ j) (c : F), SpecialLinearGroup.transvection hij c ∈ S) : S = ⊤ := by
  have hdiag : ∀ (i j : ι) (hij : i ≠ j) {c : F} (hc : c ≠ 0),
      SpecialLinearGroup.diag2n hij c hc ∈ S := by
    intro i j hij c hc
    rw [diagonal_decomposition_transvections hij hc]
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (S.mul_mem (h _ _ _ _) (h _ _ _ _))
      (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)) (h _ _ _ _)
  refine eq_top_iff.2 fun M _ => ?_
  exact SpecialLinearGroup.diagonal_transvection_induction' (· ∈ S) M hdiag h
    (fun _ _ => S.mul_mem)
end PositivityTheory.KB.SpectralGap.WordTransvectionCongruences
