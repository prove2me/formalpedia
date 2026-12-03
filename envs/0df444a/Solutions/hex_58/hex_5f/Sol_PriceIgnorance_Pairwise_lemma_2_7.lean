-- Prove2me | solution 1 for PriceIgnorance.Pairwise.lemma_2_7
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:02.788153+00:00
-- url     : https://prove2.me/submissions/9c71f2ef-1ea9-45ce-802c-19319a391a10

import Definitions.hex_39.hex_71.Def_QCSepTotal_tv
import Definitions.hex_b6.hex_10.Def_PriceIgnorance_Pairwise_Empirical

set_option autoImplicit false
open PriceIgnorance.Pairwise

theorem solution {Ω : Type*} (f : Ω → ℝ) (hf : ∃ M : ℝ, ∀ ω, |f ω| ≤ M)
    (D Dh : PMF Ω) :
    |pmfExp D f - pmfExp Dh f| ≤ 2 * supNorm f * QCSepTotal.tv D Dh := by
  have hb : BddAbove (Set.range (fun ω => |f ω|)) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨M, by rintro _ ⟨ω, rfl⟩; exact hM ω⟩
  have hfbound (ω : Ω) : |f ω| ≤ supNorm f := le_ciSup hb ω
  have hexp (P : PMF Ω) : Summable (fun ω => (P ω).toReal * f ω) := by
    apply summable_abs_iff.mp
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (g := fun ω => |(P ω).toReal * f ω|)
      (f := fun ω => (P ω).toReal * supNorm f)
    · intro ω
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hfbound ω) ENNReal.toReal_nonneg
    · exact (ENNReal.summable_toReal P.tsum_coe_ne_top).mul_right _
  have hdiff : Summable (fun ω => (D ω).toReal - (Dh ω).toReal) :=
    (ENNReal.summable_toReal D.tsum_coe_ne_top).sub
      (ENNReal.summable_toReal Dh.tsum_coe_ne_top)
  have habsdiff : Summable (fun ω => |(D ω).toReal - (Dh ω).toReal|) :=
    summable_abs_iff.mpr hdiff
  unfold pmfExp
  rw [← (hexp D).tsum_sub (hexp Dh)]
  calc
    |∑' ω, ((D ω).toReal * f ω - (Dh ω).toReal * f ω)| ≤
        ∑' ω, |(D ω).toReal * f ω - (Dh ω).toReal * f ω| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm ((hexp D).sub (hexp Dh)).norm
    _ ≤ ∑' ω, |(D ω).toReal - (Dh ω).toReal| * supNorm f := by
      apply (summable_abs_iff.mpr ((hexp D).sub (hexp Dh))).tsum_le_tsum
        _ (habsdiff.mul_right _)
      intro ω
      rw [← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (hfbound ω) (abs_nonneg _)
    _ = 2 * supNorm f * QCSepTotal.tv D Dh := by
      rw [tsum_mul_right]
      unfold QCSepTotal.tv
      ring
