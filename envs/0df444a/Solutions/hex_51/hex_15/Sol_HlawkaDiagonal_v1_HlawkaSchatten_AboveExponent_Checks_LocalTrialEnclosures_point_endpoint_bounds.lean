-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures.point_endpoint_bounds
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T10:37:29.231382+00:00
-- url     : https://prove2.me/submissions/a14be3ef-09ab-4f1b-af7c-8da8059dbb49

import Definitions.hex_3e.hex_32.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialEnclosuresV2
import Definitions.hex_d4.hex_f5.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialUniformEnclosures
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
open scoped BigOperators Topology ContDiff
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ArithmeticGraph.Indexed
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.DirectEndpointMiddleTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell541V2
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointNormalizedModel541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointSourceNormalized541
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphPrefixSemantics
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.GraphWitnessErasure
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.HalfPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.NormalizedModelFrame
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedCoefficientTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.ProjectedEndpointTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalInterval
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.RationalPower
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SemanticAuxiliary
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.SourceTemplate
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.VaryingPowerTrace
namespace HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
end HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

private theorem trialNorm_one_le {m n x p : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n)
    (hx : 0 ≤ x) (hp : 0 < p) : 1 ≤ trialNorm m n x p := by
  have hb : 1 ≤ m + n * x ^ p := le_trans hm (le_add_of_nonneg_right
    (mul_nonneg hn (Real.rpow_nonneg hx _)))
  simpa only [trialNorm, Real.one_rpow] using
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hb (by positivity : 0 ≤ 1 / p))
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

private theorem trialNorm_exponent_bounds {m n x e p E : ℝ} (hm : 1 ≤ m) (hn : 0 ≤ n)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : 0 < e) (hep : e ≤ p) (hpE : p ≤ E) :
    trialNorm m n x E ≤ trialNorm m n x p ∧
      trialNorm m n x p ≤ trialNorm m n x e := by
  have hp : 0 < p := he.trans_le hep
  have hE : 0 < E := hp.trans_le hpE
  have hxp : x ^ p ≤ x ^ e := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 he.le hep
  have hxE : x ^ E ≤ x ^ p := Real.rpow_le_rpow_of_exponent_ge' hx0 hx1 hp.le hpE
  have hb (u : ℝ) : 1 ≤ m + n * x ^ u :=
    le_trans hm (le_add_of_nonneg_right (mul_nonneg hn (Real.rpow_nonneg hx0 _)))
  have hEP : 1 / E ≤ 1 / p := one_div_le_one_div_of_le hp hpE
  have hpe : 1 / p ≤ 1 / e := one_div_le_one_div_of_le he hep
  constructor
  · unfold trialNorm
    calc
      (m + n * x ^ E) ^ (1 / E) ≤ (m + n * x ^ p) ^ (1 / E) :=
        Real.rpow_le_rpow ((by norm_num : (0 : ℝ) ≤ 1).trans (hb E))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxE hn)) (by positivity)
      _ ≤ (m + n * x ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow_of_exponent_le (hb p) hEP
  · unfold trialNorm
    calc
      (m + n * x ^ p) ^ (1 / p) ≤ (m + n * x ^ e) ^ (1 / p) :=
        Real.rpow_le_rpow ((by norm_num : (0 : ℝ) ≤ 1).trans (hb p))
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hxp hn)) (by positivity)
      _ ≤ (m + n * x ^ e) ^ (1 / e) :=
        Real.rpow_le_rpow_of_exponent_le (hb e) hpe
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

private theorem coordinate_power_bounds {x norm lo hi e p E : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hnorm : 1 ≤ norm)
    (hlo : 0 < lo) (hloNorm : lo ≤ norm) (hNormHi : norm ≤ hi)
    (he : 1 ≤ e) (hep : e ≤ p) (hpE : p ≤ E) :
    (x / hi) ^ (E - 1) ≤ (x / norm) ^ (p - 1) ∧
      (x / norm) ^ (p - 1) ≤ (x / lo) ^ (e - 1) := by
  have hn : 0 < norm := lt_of_lt_of_le (by norm_num) hnorm
  have hh : 0 < hi := hn.trans_le hNormHi
  have hy0 : 0 ≤ x / norm := div_nonneg hx0 hn.le
  have hy1 : x / norm ≤ 1 := (div_le_one hn).mpr (hx1.trans hnorm)
  have hlow : x / hi ≤ x / norm := div_le_div_of_nonneg_left hx0 hn hNormHi
  have hhigh : x / norm ≤ x / lo := div_le_div_of_nonneg_left hx0 hlo hloNorm
  have he0 : 0 ≤ e - 1 := sub_nonneg.mpr he
  have hp0 : 0 ≤ p - 1 := sub_nonneg.mpr (he.trans hep)
  have hE0 : 0 ≤ E - 1 := sub_nonneg.mpr ((he.trans hep).trans hpE)
  constructor
  · exact (Real.rpow_le_rpow (div_nonneg hx0 hh.le) hlow hE0).trans
      (Real.rpow_le_rpow_of_exponent_ge' hy0 hy1 hp0 (sub_le_sub_right hpE 1))
  · exact (Real.rpow_le_rpow_of_exponent_ge' hy0 hy1 he0 (sub_le_sub_right hep 1)).trans
      (Real.rpow_le_rpow hy0 hhigh he0)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures

theorem _root_.solution {e p E t ML MU NL NU XL XU YL YU : ℝ}
    (he : 1 ≤ e) (hep : e ≤ p) (hpE : p ≤ E) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hML0 : 0 < ML) (hNL0 : 0 < NL)
    (hML : ML ≤ trialM t E) (hMU : trialM t e ≤ MU)
    (hNL : NL ≤ trialN t E) (hNU : trialN t e ≤ NU)
    (hXL : XL ≤ (t/MU)^(E-1)) (hXU : (t/ML)^(e-1) ≤ XU)
    (hYL : YL ≤ (((1-t)/2)/NU)^(E-1)) (hYU : (((1-t)/2)/NL)^(e-1) ≤ YU) :
    (ML ≤ trialM t p ∧ trialM t p ≤ MU) ∧
    (NL ≤ trialN t p ∧ trialN t p ≤ NU) ∧
    (XL ≤ trialX t p ∧ trialX t p ≤ XU) ∧
    (YL ≤ trialY t p ∧ trialY t p ≤ YU) := by
  have he0 : 0 < e := lt_of_lt_of_le (by norm_num) he
  have hp0 : 0 < p := he0.trans_le hep
  have hz0 : 0 ≤ (1-t)/2 := by positivity
  have hz1 : (1-t)/2 ≤ 1 := by linarith
  have hM := trialNorm_exponent_bounds (m:=2) (n:=1) (by norm_num) (by norm_num)
    ht0 ht1 he0 hep hpE
  have hN := trialNorm_exponent_bounds (m:=1) (n:=2) (by norm_num) (by norm_num)
    hz0 hz1 he0 hep hpE
  have hMB : ML ≤ trialM t p ∧ trialM t p ≤ MU :=
    ⟨hML.trans hM.1, hM.2.trans hMU⟩
  have hNB : NL ≤ trialN t p ∧ trialN t p ≤ NU :=
    ⟨hNL.trans hN.1, hN.2.trans hNU⟩
  have hM1 : 1 ≤ trialM t p :=
    trialNorm_one_le (by norm_num) (by norm_num) ht0 hp0
  have hN1 : 1 ≤ trialN t p :=
    trialNorm_one_le (by norm_num) (by norm_num) hz0 hp0
  have hX := coordinate_power_bounds ht0 ht1 hM1 hML0 hMB.1 hMB.2 he hep hpE
  have hY := coordinate_power_bounds hz0 hz1 hN1 hNL0 hNB.1 hNB.2 he hep hpE
  exact ⟨hMB,hNB,⟨hXL.trans hX.1,hX.2.trans hXU⟩,⟨hYL.trans hY.1,hY.2.trans hYU⟩⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialEnclosures
