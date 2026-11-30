-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.quadratic_mean_of_log_average
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:00:40.44851+00:00
-- url     : https://prove2.me/submissions/496698ed-c1b8-4df8-8be1-d2b990f347f3

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit
import Theorems.hex_ba.hex_a5.Thm_Formalism_MainNotions_Gaps_SizeBoundsAlt_sz_jensen
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution {ι : Type} [Fintype ι] [Nonempty ι] (s n2 : ι → ℝ) (hs : ∀ σ, 0 < s σ)
    (A0 Pd : ℝ) (hLAM : -A0 ≤ (∑ σ, Real.log (s σ)) / (Fintype.card ι : ℝ))
    (hS2 : ∀ σ, s σ ^ 2 ≤ Real.exp Pd * n2 σ ^ 2) :
    (Real.sqrt (Fintype.card ι) * Real.exp (-(A0 + Pd / 2))) ^ 2 ≤ ∑ σ, n2 σ ^ 2 := by
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hJ := sz_jensen (fun σ => 2 * Real.log (s σ))
  have hsq : ∀ σ, Real.exp (2 * Real.log (s σ)) = s σ ^ 2 := by
    intro σ; rw [two_mul, Real.exp_add, Real.exp_log (hs σ)]; ring
  have hmean : -(2 * A0) ≤ (∑ σ, 2 * Real.log (s σ)) / (Fintype.card ι : ℝ) := by
    rw [← Finset.mul_sum, mul_div_assoc]; linarith
  have h3 : (Fintype.card ι : ℝ) * Real.exp (-(2 * A0)) ≤ ∑ σ, s σ ^ 2 := by
    calc (Fintype.card ι : ℝ) * Real.exp (-(2 * A0))
        ≤ (Fintype.card ι : ℝ) * Real.exp ((∑ σ, 2 * Real.log (s σ)) / (Fintype.card ι : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmean) hn0.le
      _ ≤ ∑ σ, Real.exp (2 * Real.log (s σ)) := hJ
      _ = ∑ σ, s σ ^ 2 := Finset.sum_congr rfl fun σ _ => hsq σ
  have h4 : ∑ σ, s σ ^ 2 ≤ Real.exp Pd * ∑ σ, n2 σ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun σ _ => hS2 σ
  have h6 : Real.exp (-(A0 + Pd / 2)) ^ 2 = Real.exp (-Pd) * Real.exp (-(2 * A0)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h5 : (Real.sqrt (Fintype.card ι) * Real.exp (-(A0 + Pd / 2))) ^ 2 =
      Real.exp (-Pd) * ((Fintype.card ι : ℝ) * Real.exp (-(2 * A0))) := by
    rw [mul_pow, Real.sq_sqrt hn0.le, h6]; ring
  rw [h5]
  calc Real.exp (-Pd) * ((Fintype.card ι : ℝ) * Real.exp (-(2 * A0)))
      ≤ Real.exp (-Pd) * (Real.exp Pd * ∑ σ, n2 σ ^ 2) :=
        mul_le_mul_of_nonneg_left (h3.trans h4) (Real.exp_pos _).le
    _ = ∑ σ, n2 σ ^ 2 := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
end Formalism.MainNotions.Gaps.SizeBoundsAlt
