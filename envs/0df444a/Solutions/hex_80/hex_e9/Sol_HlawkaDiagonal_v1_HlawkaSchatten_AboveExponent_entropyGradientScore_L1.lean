-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.entropyGradientScore_L1
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:26.633504+00:00
-- url     : https://prove2.me/submissions/2bdbcf5a-89cf-4f22-a092-351ccbbbb0c9

import Definitions.hex_2d.hex_20.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_EntropyValues
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_ff.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_threeEntropy_bounds
import Theorems.hex_18.hex_68.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_threePoint_entropySignMajorant_bound
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private noncomputable def scalarScore (p H x : ℝ) : ℝ :=
  -Real.log x - H + (H - 11 / 20) / p
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem pair_entropy_lower {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hb0 : b = 0
  · simp [hb0]
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  have hla := Real.log_le_log ha' (show a ≤ a + b by linarith only [hb])
  have hlb := Real.log_le_log hb' (show b ≤ a + b by linarith only [ha])
  have hma := mul_le_mul_of_nonneg_left hla ha
  have hmb := mul_le_mul_of_nonneg_left hlb hb
  dsimp only [Real.negMulLog]
  nlinarith only [hma, hmb]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem pair_entropy_upper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.negMulLog a + Real.negMulLog b ≤
      Real.negMulLog (a + b) + (a + b) * Real.log 2 := by
  have hc : (1 / 2 : ℝ) * Real.negMulLog a + (1 / 2) * Real.negMulLog b ≤
      Real.negMulLog ((1 / 2) * a + (1 / 2) * b) :=
    Real.concaveOn_negMulLog.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have he : (1 / 2 : ℝ) * a + (1 / 2) * b = (a + b) * (1 / 2) := by ring
  have hh : Real.negMulLog (1 / 2 : ℝ) = Real.log 2 / 2 := by
    unfold Real.negMulLog
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    ring
  rw [he, Real.negMulLog_mul, hh] at hc
  nlinarith only [hc]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem group_score_bound {p z HP HN : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hP : HP ≤ Real.negMulLog z + z * Real.log 2)
    (hN : Real.negMulLog (1 - z) ≤ HN) :
    2 * HP - 2 * z * (HP + HN) + (2 * z - 1) * (HP + HN - 11 / 20) / p ≤
      (33 / 50 : ℝ) := by
  have hp0 : 0 < p := by linarith only [hp.1]
  let k : ℝ := 1 / p
  have hk0 : 0 ≤ k := (one_div_pos.mpr hp0).le
  have hk1 : k ≤ (10 / 27 : ℝ) := (div_le_iff₀ hp0).mpr (by nlinarith only [hp.1])
  have hkdiff : 0 ≤ 1 - k := by linarith only [hk1]
  have hzcomp : 0 ≤ 1 - z := sub_nonneg.mpr hz.2
  let A : ℝ := 2 * (1 - z) + (2 * z - 1) * k
  let B : ℝ := -2 * z + (2 * z - 1) * k
  have hA : 0 ≤ A := by
    have hm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hzcomp) hkdiff
    dsimp only [A]
    nlinarith only [hm, hk0]
  have hB : B ≤ 0 := by
    have hm := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz.1) hkdiff
    dsimp only [B]
    nlinarith only [hm, hk0]
  have hmp := mul_le_mul_of_nonneg_left hP hA
  have hmn := mul_le_mul_of_nonpos_left hN hB
  have hbound : A * (Real.negMulLog z + z * Real.log 2) +
      B * Real.negMulLog (1 - z) - (2 * z - 1) * k * (11 / 20) ≤ (33 / 50 : ℝ) := by
    by_cases hz0 : z = 0
    · subst z
      simp only [sub_zero, Real.negMulLog_zero, Real.negMulLog_one, zero_mul,
        zero_add, mul_zero, add_zero] at hP hN ⊢
      nlinarith only [hk1]
    by_cases hz1 : z = 1
    · subst z
      dsimp only [A, B]
      simp only [Real.negMulLog_one, sub_self, Real.negMulLog_zero, mul_zero, zero_add,
        one_mul, zero_mul, add_zero]
      have hm := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hk0
      nlinarith only [hm, hk0, hk1]
    have hz0' : 0 < z := lt_of_le_of_ne hz.1 (Ne.symm hz0)
    have hz1' : z < 1 := lt_of_le_of_ne hz.2 hz1
    have hlog : Real.log (2 * (1 - z) / z) =
        Real.log 2 + Real.log (1 - z) - Real.log z := by
      rw [Real.log_div (mul_pos (by norm_num) (sub_pos.mpr hz1')).ne' hz0'.ne',
        Real.log_mul (by norm_num) (sub_pos.mpr hz1').ne']
    have hscalar := threePoint_entropySignMajorant_bound hp ⟨hz0', hz1'⟩
    rw [hlog] at hscalar
    convert! hscalar using 1 <;> dsimp only [A, B, k, Real.negMulLog]
    all_goals ring
  calc
    _ = A * HP + B * HN - (2 * z - 1) * k * (11 / 20) := by
      dsimp only [A, B, k]
      ring
    _ ≤ A * (Real.negMulLog z + z * Real.log 2) +
        B * Real.negMulLog (1 - z) - (2 * z - 1) * k * (11 / 20) := by
      linarith only [hmp, hmn]
    _ ≤ (33 / 50 : ℝ) := hbound
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem score_pair_bound {p a b c H : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (hH : H = Real.negMulLog a + Real.negMulLog b + Real.negMulLog c) :
    a * scalarScore p H a + b * scalarScore p H b - c * scalarScore p H c ≤ (33 / 50 : ℝ) := by
  have hz : a + b ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [ha, hb], by linarith only [hs, hc]⟩
  have hN : Real.negMulLog (1 - (a + b)) ≤ Real.negMulLog c := by
    rw [show 1 - (a + b) = c by linarith only [hs]]
  have hm := group_score_bound hp hz (pair_entropy_upper ha hb) hN
  rw [← hH] at hm
  have hc1 : c = 1 - a - b := by linarith only [hs]
  have he : a * scalarScore p H a + b * scalarScore p H b - c * scalarScore p H c =
      2 * (Real.negMulLog a + Real.negMulLog b) - 2 * (a + b) * H +
        (2 * (a + b) - 1) * (H - 11 / 20) / p := by
    dsimp only [scalarScore]
    rw [hH]
    dsimp only [Real.negMulLog]
    rw [hc1]
    ring
  rw [he]
  exact hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem score_single_bound {p a b c H : ℝ}
    (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (hH : H = Real.negMulLog a + Real.negMulLog b + Real.negMulLog c) :
    a * scalarScore p H a - b * scalarScore p H b - c * scalarScore p H c ≤ (33 / 50 : ℝ) := by
  have hz : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith only [hs, hb, hc]⟩
  have hP : Real.negMulLog a ≤ Real.negMulLog a + a * Real.log 2 := by
    have hm := mul_nonneg ha (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    linarith only [hm]
  have hN : Real.negMulLog (1 - a) ≤ Real.negMulLog b + Real.negMulLog c := by
    rw [show 1 - a = b + c by linarith only [hs]]
    exact pair_entropy_lower hb hc
  have hm := group_score_bound hp hz hP hN
  rw [show Real.negMulLog a + (Real.negMulLog b + Real.negMulLog c) = H by rw [hH]; ring] at hm
  have hc1 : c = 1 - a - b := by linarith only [hs]
  have he : a * scalarScore p H a - b * scalarScore p H b - c * scalarScore p H c =
      2 * Real.negMulLog a - 2 * a * H + (2 * a - 1) * (H - 11 / 20) / p := by
    dsimp only [scalarScore]
    rw [hH]
    dsimp only [Real.negMulLog]
    rw [hc1]
    ring
  rw [he]
  exact hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

private theorem abs_triple_of_signs {a b c M : ℝ}
    (h0 : a + b + c ≤ M) (h1 : a + b - c ≤ M) (h2 : a - b + c ≤ M)
    (h3 : -a + b + c ≤ M) (h4 : a - b - c ≤ M) (h5 : -a + b - c ≤ M)
    (h6 : -a - b + c ≤ M) (h7 : -a - b - c ≤ M) : |a| + |b| + |c| ≤ M := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    rcases le_total 0 c with hc | hc
  all_goals first | rw [abs_of_nonneg ha] | rw [abs_of_nonpos ha]
  all_goals first | rw [abs_of_nonneg hb] | rw [abs_of_nonpos hb]
  all_goals first | rw [abs_of_nonneg hc] | rw [abs_of_nonpos hc]
  all_goals linarith only [h0, h1, h2, h3, h4, h5, h6, h7]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- The complete simplex first moment retains zero atoms and every sign pattern. -/
theorem _root_.solution {p : ℝ} (hp : p ∈ Set.Icc (27 / 10 : ℝ) (17 / 4))
    (r : Fin 3 → ℝ) (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) :
    ∑ i, r i * |entropyGradientScore p r i| ≤ (33 / 50 : ℝ) := by
  let H := threeEntropy r
  let u := fun i : Fin 3 => r i * entropyGradientScore p r i
  have hs3 : r 0 + r 1 + r 2 = 1 := by simpa only [Fin.sum_univ_three] using hs
  have hH : H = Real.negMulLog (r 0) + Real.negMulLog (r 1) + Real.negMulLog (r 2) := by
    simp only [H, threeEntropy, Fin.sum_univ_three]
  have htotal : |u 0 + u 1 + u 2| ≤ (33 / 50 : ℝ) := by
    have hp0 : 0 < p := by linarith only [hp.1]
    have he : u 0 + u 1 + u 2 = (H - 11 / 20) / p := by
      change r 0 * scalarScore p H (r 0) + r 1 * scalarScore p H (r 1) +
        r 2 * scalarScore p H (r 2) = (H - 11 / 20) / p
      dsimp only [scalarScore]
      rw [hH]
      dsimp only [Real.negMulLog]
      rw [show r 2 = 1 - r 0 - r 1 by linarith only [hs3]]
      ring
    obtain ⟨hH0, hH1⟩ := threeEntropy_bounds r hr hs
    rw [he, abs_div, abs_of_pos hp0]
    apply (div_le_iff₀ hp0).mpr
    apply le_trans (show |H - 11 / 20| ≤ (11 / 20 : ℝ) from by
      apply abs_le.mpr
      constructor
      · dsimp only [H]
        linarith only [hH0]
      · dsimp only [H]
        linarith only [hH1, Real.log_three_lt_d9])
    nlinarith only [hp.1]
  have hpair01 := score_pair_bound (H := H) hp (hr 0) (hr 1) (hr 2) hs3 hH
  have hpair02 := score_pair_bound (H := H) hp (hr 0) (hr 2) (hr 1)
    (by linarith only [hs3]) (by rw [hH]; ring)
  have hpair12 := score_pair_bound (H := H) hp (hr 1) (hr 2) (hr 0)
    (by linarith only [hs3]) (by rw [hH]; ring)
  have hsingle0 := score_single_bound (H := H) hp (hr 0) (hr 1) (hr 2) hs3 hH
  have hsingle1 := score_single_bound (H := H) hp (hr 1) (hr 0) (hr 2)
    (by linarith only [hs3]) (by rw [hH]; ring)
  have hsingle2 := score_single_bound (H := H) hp (hr 2) (hr 0) (hr 1)
    (by linarith only [hs3]) (by rw [hH]; ring)
  have hbound : |u 0| + |u 1| + |u 2| ≤ (33 / 50 : ℝ) := by
    apply abs_triple_of_signs
    · exact (abs_le.mp htotal).2
    · simpa only [u, entropyGradientScore, scalarScore] using hpair01
    · convert! hpair02 using 1 <;> dsimp only [u, entropyGradientScore, scalarScore] <;> ring
    · convert! hpair12 using 1 <;> dsimp only [u, entropyGradientScore, scalarScore] <;> ring
    · simpa only [u, entropyGradientScore, scalarScore] using hsingle0
    · convert! hsingle1 using 1 <;> dsimp only [u, entropyGradientScore, scalarScore] <;> ring
    · convert! hsingle2 using 1 <;> dsimp only [u, entropyGradientScore, scalarScore] <;> ring
    · linarith only [(abs_le.mp htotal).1]
  simp only [Fin.sum_univ_three]
  convert! hbound using 1
  simp only [u, abs_mul, abs_of_nonneg (hr 0), abs_of_nonneg (hr 1), abs_of_nonneg (hr 2)]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
