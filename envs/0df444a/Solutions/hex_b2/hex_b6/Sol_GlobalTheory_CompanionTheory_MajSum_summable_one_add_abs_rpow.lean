-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajSum.summable_one_add_abs_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:29.17968+00:00
-- url     : https://prove2.me/submissions/f5608293-3896-494c-bb38-3423933d9b23

import Mathlib
import Definitions.hex_d6.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajSum
namespace GlobalTheory.CompanionTheory.MajSum
theorem _root_.solution {s : ℝ} (hs : 1 < s) :
    Summable fun m : ℤ => ((1 + |(m : ℝ)|) ^ s)⁻¹ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_abs_int_rpow hs) ?_
  have hcof : ({0} : Set ℤ)ᶜ ∈ cofinite := (Set.finite_singleton (0 : ℤ)).compl_mem_cofinite
  have hev : ∀ᶠ m : ℤ in cofinite, ‖((1 + |(m : ℝ)|) ^ s)⁻¹‖ ≤ |(m : ℝ)| ^ (-s) := by
    filter_upwards [hcof] with m hm
    have hm' : m ≠ 0 := by simpa using hm
    have hm0 : 0 < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast hm')
    have hpos : 0 < 1 + |(m : ℝ)| := by linarith
    rw [Real.norm_of_nonneg (inv_nonneg.2 (Real.rpow_nonneg hpos.le s)), Real.rpow_neg hm0.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hm0 s)
      (Real.rpow_le_rpow hm0.le (by linarith) (by linarith))
  simpa [Filter.eventually_cofinite] using hev
end GlobalTheory.CompanionTheory.MajSum
