-- Prove2me | solution 1 for GlobalTheory.Lin.LogFree.sum_log_div_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:23:07.799664+00:00
-- url     : https://prove2.me/submissions/31d33f00-4b8d-4b4e-9cdb-e52accfb312e

import Mathlib
import Definitions.hex_50.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ZerosDisc
import Definitions.hex_0b.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ZeroFreePrincipal
import Definitions.hex_d8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogFactorialEqSumVonMangoldtMulDiv
import Definitions.hex_e4.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZerosInWindowFiniteAndPosOrder
import Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DirichletLFewZerosSmallDiscStatement
import Definitions.hex_76.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLargeVonMangoldtLogPowerSeriesNearZeroStatement
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LargeMeanOfLargeDerivativeStatement
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PrimeMeanValueCharactersTwistIntegralLeStatement
import Definitions.hex_3c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogFreeZeroDensityDirichletOneModulus
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_9f.hex_31.Thm_GlobalTheory_mertens_first_vonMangoldt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory Filter Topology GlobalTheory.Lin
open scoped Classical
open GlobalTheory GlobalTheory.Lin GlobalTheory.Lin.LogFree
namespace GlobalTheory.Lin.LogFree
theorem _root_.solution : ∃ CM : ℝ, 0 ≤ CM ∧ ∀ N y : ℝ, 1 ≤ y →
    ∑ p ∈ primesIoc N y, (p : ℝ) * ‖(Real.log p : ℂ) / p‖ ^ 2 / Real.log p ≤ Real.log y + CM := by
  obtain ⟨CM, h0, H⟩ := GlobalTheory.mertens_first_vonMangoldt
  refine ⟨CM, h0, fun N y hy => ?_⟩
  have h1 := (abs_le.1 (H y hy)).2
  have : ∑ p ∈ primesIoc N y, (p : ℝ) * ‖(Real.log p : ℂ) / p‖ ^ 2 / Real.log p ≤
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Λ n / (n : ℝ) := by
    refine (le_of_eq (Finset.sum_congr rfl fun p hp => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => Λ n / (n : ℝ)) ?_
        fun _ _ _ => div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    · have hpp := (Finset.mem_filter.1 hp).2
      have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hpp.one_lt)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
      rw [vonMangoldt_apply_prime hpp, norm_div, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg hl.le]
      field_simp
    · intro p hp
      have := Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1
      exact Finset.mem_Icc.2 ⟨by omega, this.2⟩
  linarith
end GlobalTheory.Lin.LogFree
