-- Prove2me | solution 1 for Nikodym.LowerBound.exists_bounded_rep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:40:11.771067+00:00
-- url     : https://prove2.me/submissions/2c6a2f6c-22db-4121-8506-2fce63a383c9

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Theorems.hex_10.hex_4d.Thm_Nikodym_LowerBound_exists_bounded_rep_pow
import Theorems.hex_ff.hex_db.Thm_Nikodym_LowerBound_restrictTotalDegree_mono


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
open scoped Pointwise
variable {K : Type*} [Field K] {d : ℕ}
variable {g : Fin d → Polynomial K} {q : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (hg : ∀ i, (g i).Monic) (hdeg : ∀ i, (g i).natDegree = q)
    (hq : 1 ≤ q) (r : ℕ) (f : MvPolynomial (Fin d) K) :
    ∃ f' ∈ restrictTotalDegree (Fin d) K (q * (r - 1) + d * (q - 1)),
      f - f' ∈ gridIdeal g ^ r := by
  induction r with
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | succ r ih =>
    obtain ⟨f', hf', hmem⟩ := ih
    obtain ⟨j', hj', hmem'⟩ := exists_bounded_rep_pow hg hdeg hq r hmem
    refine ⟨f' + j', Submodule.add_mem _ ?_ ?_, ?_⟩
    · refine restrictTotalDegree_mono ?_ hf'
      rw [Nat.add_sub_cancel]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.sub_le r 1)) _
    · rwa [Nat.add_sub_cancel]
    · rwa [← sub_sub]
end Nikodym.LowerBound
