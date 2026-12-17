-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_397_399_61d20_31d10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T12:46:49.497906+00:00
-- url     : https://prove2.me/submissions/b1c03c92-7463-4292-af2f-981969dd9b3e

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators
set_option Elab.async false


section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem lpNorm_lower_exponent_bound_three {r p : ℝ} (hr : 0<r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm r v≤(3:ℝ)^(1/r-1/p)*lpNorm p v := by
  have hp := hr.trans_le hrp
  have hRatio : 1≤p/r := (le_div_iff₀ hr).mpr (by simpa using hrp)
  have hProduct : r*(p/r)=p := by field_simp
  have hS := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i ↦ ‖v i‖^r) hRatio
    (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Real.rpow_mul (norm_nonneg _),hProduct] at hS
  rw [←lpNorm_rpow hr,←lpNorm_rpow hp,←Real.rpow_mul (lpNorm_nonneg r v),hProduct] at hS
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg r v) _) hS
    (show 0≤1/p by positivity)
  have inverse : p*(1/p)=1 := by field_simp
  have loss : (p/r-1)*(1/p)=1/r-1/p := by field_simp
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg p v) _),
    ←Real.rpow_mul (lpNorm_nonneg r v),
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (show (0:ℝ)≤3 by norm_num),
    inverse,loss,Real.rpow_one,Real.rpow_one] at hRoot

theorem lpNorm_decreases_exponent_three {r p : ℝ} (hr : 1≤r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm p v≤lpNorm r v := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp := hr₀.trans_le hrp
  by_cases zero : v=0
  · rw [zero,lpNorm_zero hp,lpNorm_zero hr₀]
  have hN := lpNorm_pos hr₀ zero
  have hBound (j : Fin 3) : ‖v j‖/lpNorm r v≤1 := (div_le_one hN).mpr (norm_apply_le_lpNorm hr v j)
  have mass : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^r)=1 := by
    simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hr₀]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have bound : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^p)≤1 :=
    (Finset.sum_le_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hN.le) (hBound j) hr₀.le hrp)).trans_eq mass
  simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hp] at bound
  have powers := (div_le_one (Real.rpow_pos_of_pos hN p)).mp bound
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p v) hN.le hp).mp powers

end HlawkaSchatten.DiagonalConstruction
end


section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem ordinary_pair_projection {r p b loss : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℝ)
    (growth : ∀ i, coefficient i * lpNorm p (P i) ≤ lpNorm r (P i)) :
    ∑ i, coefficient i * lpNorm p (P i) ≤ loss *
      (lpNorm p (pairOrbitRow P 0) + lpNorm p (pairOrbitRow P 1) +
        lpNorm p (pairOrbitRow P 2) + lpNorm p (pairOrbitTotal P)) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : 0 < p := hr₀.trans_le hrp
  have loss_exponent : 1 / r - 1 / p ≤ 1 / r - 1 / b :=
    sub_le_sub_left (one_div_le_one_div_of_le hp hpb) _
  have factor := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    loss_exponent).trans loss_bound
  have bound (v : Fin 3 → ℝ) : lpNorm r v ≤ loss * lpNorm p v :=
    (lpNorm_lower_exponent_bound_three hr₀ hrp v).trans
      (mul_le_mul_of_nonneg_right factor (lpNorm_nonneg p v))
  have ordinary_bound := ordinary (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)
  have deficit : 0 ≤ hlawkaDeficit r 1 (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) := by
    unfold hlawkaDeficit
    simp only [tripleGap, pairGapSum, pairGap] at ordinary_bound
    linarith only [ordinary_bound]
  rw [pair_orbit_cost_eq_deficit] at deficit
  simp only [pairOrbitCost] at deficit
  have mass : ∑ i, coefficient i * lpNorm p (P i) ≤ pairOrbitMass r P :=
    Finset.sum_le_sum (fun i _ ↦ growth i)
  simp only [pairOrbitMass, Fin.sum_univ_three] at mass ⊢
  simp only [mul_add]
  linarith only [mass, deficit, bound (pairOrbitRow P 0), bound (pairOrbitRow P 1),
    bound (pairOrbitRow P 2), bound (pairOrbitTotal P)]

end HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def ordinaryPairProjectionRow (coefficient : Fin 3 → ℚ) (loss : ℚ) : Row 16 :=
  asRow ((fun t ↦ coefficient 0 * pairNormForm 0 t) +
    (fun t ↦ coefficient 1 * pairNormForm 1 t) + (fun t ↦ coefficient 2 * pairNormForm 2 t) -
    (fun t ↦ loss * (rowForm 0 + rowForm 1 + rowForm 2 + totalNormForm) t))

theorem ordinaryPairProjectionRow.sound {r p b : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℚ) (loss : ℚ)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (growth : ∀ i, (coefficient i : ℝ) * lpNorm p (P i) ≤ lpNorm r (P i)) :
    (ordinaryPairProjectionRow coefficient loss).eval (chartPoint p (pairOrbitRow P)) ≤
      (ordinaryPairProjectionRow coefficient loss).bound := by
  have projection := ordinary_pair_projection hr hrp hpb ordinary loss_bound P
    (fun i ↦ (coefficient i : ℝ)) growth
  rw [Fin.sum_univ_three] at projection
  simp only [ordinaryPairProjectionRow, asRow_eval, asRow_bound, dot_sub, dot_add, dot_mul_const,
    dot_pairNorm, dot_row, dot_totalNorm, pairOrbit_pair_eq, pairOrbit_total_eq, Rat.cast_zero]
  exact sub_nonpos.mpr projection

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay88_anchorFacts :
    (55517/50000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    scalarEnvelope (61/20 : ℝ) (821631/1000000 : ℝ)<cyclicRatio (61/20 : ℝ) (86099/100000 : ℝ) ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/(61/20 : ℝ))≤1 := by
  let v0 : ℝ := (61/20 : ℝ)
  have h0 : (⟨(61/20:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (61/20:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86099/100000 : ℝ)
  have h8 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v10 : ℝ := (13901/100000 : ℝ)
  have h10 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v12 : ℝ := (113901/100000 : ℝ)
  have h12 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (821631/1000000 : ℝ)
  have h16 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(316748255567/500000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6334965111340,6334965111343)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(24338310767/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (24338310767,24338310770)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(82821193907309/10000000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,82821193907312)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2746213485431/5000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5492426970862,5492426970865)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(1316748255567/500000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(24338310767/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(82869870528843/10000000000000:ℚ), (20717467632213/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7746213485431/5000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7746213485431/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2747322133143/2000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1316748255567/500000000000:ℚ) (13736610665715,13736610665718)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13736610665715,13736610665718)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20003853215837/10000000000000:ℚ), (125024082599/62500000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82869870528843/10000000000000:ℚ) (20003853215837,20003853215840)) (right:=powerIntervalFromScaled (20717467632213/2500000000000:ℚ) (20003853215837,20003853215840)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9196781937567/10000000000000:ℚ), (9196781937571/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7746213485431/10000000000000:ℚ) (9196781937567,9196781937570)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9196781937571)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(291248746909/200000000000:ℚ), (14562437345457/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14336171848731/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14336171848734)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16329043097423/10000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5443014365807/10000000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(396241438173/1000000000000:ℚ), (3962414381733/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5437562654543/10000000000000:ℚ), (108751253091/200000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(803218062429/10000000000000:ℚ), (803218062433/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6037585618267/10000000000000:ℚ), (603758561827/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1387934724121/1250000000000:ℚ), (11103477792989/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(803218062429/5000000000000:ℚ), (803218062433/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(138792477677/125000000000:ℚ), (1387924776777/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1387934724121/1250000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(1387924776777/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7168085924367/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86099/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using ((by norm_num : (55517/50000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (1387924776777/1250000000000 : ℝ)<(1387934724121/1250000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86099/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86099/100000 : ℝ) := by
  have hpI : (⟨(61/20:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86099/100000 : ℝ)
  have h6 : (⟨(86099/100000:ℚ), (86099/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86099/100000:ℚ)
  let v8 : ℝ := (13901/100000 : ℝ)
  have h8 : (⟨(13901/100000:ℚ), (13901/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13901/100000:ℚ)
  let v10 : ℝ := (113901/100000 : ℝ)
  have h10 : (⟨(113901/100000:ℚ), (113901/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113901/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(50/153:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (821631/1000000 : ℝ)
  have h14 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (821631/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (20/61 : ℝ)
  have h18 : (⟨(20/61:ℚ), (20/61:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (20/61:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (10/9333:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(821631/1000000:ℚ), (821631/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3162745254957/5000000000000:ℚ), (6334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) (right:=powerIntervalFromScaled (86099/100000:ℚ) (6325490509914,6334965111343)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(23862772047/10000000000000:ℚ), (2433831077/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) (right:=powerIntervalFromScaled (13901/100000:ℚ) (23862772047,24338310770)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(82821193907309/10000000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (82821193907309,83397260867291)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5481646928103/10000000000000:ℚ), (1098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (5481646928103,5492426970865)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13162745254957/5000000000000:ℚ), (26334965111343/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(23862772047/5000000000000:ℚ), (2433831077/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(82868919451403/10000000000000:ℚ), (83445937488831/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15481646928103/10000000000000:ℚ), (3098485394173/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7740823464051/10000000000000:ℚ), (7746213485433/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6860376274679/5000000000000:ℚ), (6868305332859/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13162745254957/5000000000000:ℚ) (13720752549358,13734990123056)) (right:=powerIntervalFromScaled (26334965111343/10000000000000:ℚ) (13722366121467,13736610665718)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19958504610813/10000000000000:ℚ), (80197357089/40000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (82868919451403/10000000000000:ℚ) (19958504610813,20003777943621)) (right:=powerIntervalFromScaled (83445937488831/10000000000000:ℚ) (20003814098512,20049339272250)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4597341647059/5000000000000:ℚ), (919929881777/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7740823464051/10000000000000:ℚ) (9194683294118,9197206459393)) (right:=powerIntervalFromScaled (7746213485433/10000000000000:ℚ) (9196781937568,9199298817770)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14529424394783/10000000000000:ℚ), (7306209772433/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14319306287399/10000000000000:ℚ), (7168085924367/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14336171848734)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1630983305441/1000000000000:ℚ), (16329043097427/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(679576377267/1250000000000:ℚ), (5443014365809/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3957752862359/10000000000000:ℚ), (3966994045137/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2693790227567/5000000000000:ℚ), (5470575605217/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(80070118223/1000000000000:ℚ), (402658352941/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-748361945119/5000000000000:ℚ), (-1496723890237/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86099, 50000, -1⟩ ⟨86099, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-474084681299/5000000000000:ℚ), (-189350255273/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-58027964991/200000000000:ℚ), (-2887591392913/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1102125048139/10000000000000:ℚ), (-1096485748397/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2419881494269/2500000000000:ℚ), (4841562175693/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13162745254957, 10000000000000, 1⟩ ⟨26334965111343, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-431409975981/400000000000:ℚ), (-10776011725473/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4933023514983/2500000000000:ℚ), (-19732094059931/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13901, 12500, -3⟩ ⟨13901, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-24012291869/5000000000000:ℚ), (-2942890391/625000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-24012291869/2500000000000:ℚ), (-2942890391/312500000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(1793977407733/312500000000:ℚ), (5780657623659/1000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(2865561393999/500000000000:ℚ), (28856201872039/5000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(174799245033939/10000000000000:ℚ), (176599955456879/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20947603957033/10000000000000:ℚ), (21310758801489/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(10573374913507/5000000000000:ℚ), (2652017342437/1250000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨82868919451403, 80000000000000, 3⟩ ⟨83445937488831, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-268534782463/10000000000000:ℚ), (6560358979/400000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(50218371789/2500000000000:ℚ), (210111161209/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(19875190469/2500000000000:ℚ), (41675486267/5000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(8566335017/2000000000000:ℚ), (22798889851/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6033005954863/10000000000000:ℚ), (6042247137641/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753122077889/2000000000000:ℚ), (4414592508449/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(1050747694301/1000000000000:ℚ), (5474629187/5000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(184208898117/200000000000:ℚ), (9667302798187/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1850655316187/2000000000000:ℚ), (9712900577889/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(1451301158027/5000000000000:ℚ), (74817993631/250000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30919288702701/10000000000000:ℚ), (6692546563591/2000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-491159724559/2500000000000:ℚ), (-392927779647/2000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨821631, 500000, -1⟩ ⟨821631, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1079063567269/10000000000000:ℚ), (-538472839067/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(41/20:ℚ), (103/50:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6671665173421/10000000000000:ℚ), (3342392735221/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) (right:=powerIntervalFromScaled (821631/1000000:ℚ) (6671665173421,6684785470442)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-825483628961/2500000000000:ℚ), (-821171079577/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7740823464051/5000000000000:ℚ), (7746213485433/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-66650178821/312500000000:ℚ), (-265023382431/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2560770203473/10000000000000:ℚ), (-79806547359/312500000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7740823464051, 5000000000000, -1⟩ ⟨7746213485433, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(6578184269/156250000000:ℚ), (17623325761/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(178369/1000000:ℚ), (178369/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(205005808061/1250000000000:ℚ), (1640869730827/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(69046578259/10000000000000:ℚ), (14458790899/2000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(32056119161/5000000000000:ℚ), (32426749839/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(32056119161/2500000000000:ℚ), (32426749839/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(53232731157/100000000000:ℚ), (5638077564217/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (821631/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7306209772433/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(919929881777/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30919288702701/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5638077564217/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(821631/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7306209772433/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (919929881777/1000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86099/100000 : ℝ)|=(13901/100000 : ℝ) by norm_num, show |(2:ℝ)-(86099/100000 : ℝ)|=(113901/100000 : ℝ) by norm_num, show (1:ℝ)/(61/20 : ℝ)=(20/61 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5638077564217/10000000000000 : ℝ)≤(30919288702701/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary61d20To153d50 (p : ℝ) (ha : (61/20 : ℝ)≤p) (hb : p≤(153/50 : ℝ)) :
    1<affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p ∧ affineFrameK (61/20 : ℝ) (55517/50000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (10899/15625 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (61/20 : ℝ) (153/50 : ℝ),
      0<affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86099/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86099/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (61/20 : ℝ) (821631/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86099/100000 : ℝ) := by
    intro x hx
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(61/20 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(10899/15625 : ℝ))).trans localReplay88_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[907623728385605772337899105735097937938589405708094115347843575391240324190470402856736072742349550854140274398911940966209513370850505786781883276659292917452230258903499526515927770297081809608967424949135706646122828391010192226147711176207892660180633889908956449390600979643510381842840980224844499561509243323989838040081439533963136953205841817834370238169056535037942584607099458769092036631924770946021891,
  952321563556135230112683006366209868567622235355491005955539225715633532269418367537958102367024718214834371024577278659790573927006903422199765029500257402650862633797086025377196892271981738267572166938865154700765775163423219526704040881840038315494063063354130959494321183428865333421688079925452144753601492919541373552049353147832661898399089650978995651977232231319476450830286680903330273833404988729970960,
  53508845676546180940486403320951772785870341240897145282317998824777421532567968625688008131537028426545261974841175880890096826471029160527356475411753798075225557857257955052315313029043390699702284244208475350629539230093490178501]

private def localReplay425_model : ClippedChartReplay 64 41 10 1 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (153/103:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ)]

private def localReplay425_tree : ClippedChartTree 41 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3179360412441990302525385958825588928335286949221709300818508424367208392132232325701616835971687847878779856074182407178245186215193505102287679737890608471300503960420456287845501781862046205647794720535365708725125348798995581928616139810943232 (-1830941489945501264367/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3087452590867402050756013223186882176727274566314791245708703772069387714161614686734938249171624965714288925903725042516268700618868974086772815507500943058938914411841329570126841770214810428672433283361765988759401842769103746046715021356580992 (-222251659612063341/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2951857579685259950804722065777604407756922125191726489669055664686764162821769090752149184062063487503029166384643746897972860546510902894272202040728121347749058096878185461929667492260500190273627637286649499518711930881643234588355838428225666 (-849963169580131161/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3166470176806773126309598342314466930138014679065627860822559544429654615783211439257711191043642663708370526647327230532316879027548500599825271334763761388778408430815432430310693485921182479696975423573540741012602002875889548341906763709743361 (-911759117431761113079/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3025136062905500784779364824496968340333736360067992833842424935641777838743276358565164141406448193229140907824644923120677291599141849153717432866192183990006302293626162362277878759815245709280735016042298719214071593652246325125303245281493249 (-87106313168876822961/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3151768116624871209145457668602987297541308013381948922876936114291448004952272670728326474402566481498178830456800523042821652760088174161425876486074385581231412281152442638686657536103558637120892606700050321394577856868483803839510958884585729 (-226881439870069467/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3112286073853710607673622844134844469582018699151023820959587299600641741854992142989811472862497364309499967171783461107668083490274956461453127655081805264400345698987643871902048926166241623984443143006360804006943929720247469808808791249322112 (-448078627396790035533/125000000000000000000:ℚ) true))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay425_directCaps : Array ℕ := #[544632303979475895326648, 680093951923400994327657, 640204254703331254629750, 550136209687118976936232, 412430596598270174536634, 678450372359697336276220, 485370518182626524873945, 653745696146144690121139, 696723169286313265082408, 1066339840015174764511529, 118482476165077457756863, 859108881825437323158988, 784415603376761463508528, 406351443846329238761217, 644681499217330039433691, 600479876727596310634577, 252467969327243823232955, 1318960110455119435404418, 817376745973498844585784, 395921576120135914072554, 882351366980480510141534, 600479876727596310634577, 819715448183806749571712, 475503981844940389818248, 484582351103476683162343, 565864307943489156477549, 439331411633934684737692, 347917653100159018906269, 1180298959809279650647036, 991578446229955552292499, 35143804774704276423887, 741343175192802068513747, 978161881933418216325664, 465183923614177816033553, 191553632169563660234204, 911007628283923025517382, 301647907034642084414130, 105764030257753329735814, 1193116617908898270550250, 83777882548921109375633, 542192179799298965494294]

private def localReplay425_directCoeff (j : Fin 41) (i : Fin 3) : ℤ :=
  let code := localReplay425_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay425_directUpper (j : Fin 41) (i : Fin 3) : ℕ :=
  (localReplay425_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay425_directValid (j : Fin 41) : Prop :=
  (∀ i : Fin 3, (localReplay425_directCoeff j i).natAbs≤100000000 ∧
    (localReplay425_directCoeff j i).natAbs^153≤(100000000:ℕ)^50*(localReplay425_directUpper j i)^103) ∧
  localReplay425_directUpper j 0 + localReplay425_directUpper j 1 + localReplay425_directUpper j 2≤100000000

private theorem localReplay425_support_checked : ∀ j, localReplay425_directValid j := by
  decide +kernel

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed397Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay425_model p (61/20:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay425_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay425_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay425_support_checked j
      have power (i : Fin 3) :
          (localReplay425_directCoeff j i).natAbs^153 * (100000000:ℕ)^103 ≤
            (localReplay425_directUpper j i)^103 * (100000000:ℕ)^153 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^103) (h.1 i).2
        convert H using 1
        rw [show (153:ℕ)=50+103 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (153/50:ℝ)) (m := 153) (n := 103) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay425_directCoeff j) (localReplay425_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay425_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay425_tree.sound_of_rows hCore ranges localReplay425_tree_checked

theorem exclude300Mixed397Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (397:Fin 409)).1 (representativePattern (397:Fin 409)).2) : False := by
  rw [show representativePattern (397:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(61/20 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(153/50 : ℝ))≤(((419015420007/400000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(153/50 : ℝ)=(35050/829107 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(419015420007/400000000000:ℚ)) (p:=(35050/829107:ℚ)) ⟨3, 2, 1⟩ ⟨419015420007, 400000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed397Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(-419015420007/400000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-419015420007/400000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (419015420007/400000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(153/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (419015420007/400000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase397

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase399

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[216831427566063989621365474125992190715490193410947126308628644926615228287317668547468805649670329385741195820610388114882639584067041983410919984634580747699735124837263634948696213664492473715616375439986482765186390817655026505352432622159045288339511214076101001205961348941218074605141816523523322909899512021370771068345889678028178535432688944465734062803210683218566771291711651247529175206967326613512226,
  892830028234730621907432655803429959952325593318417596155886032794109494147482366478327221089867511732203798946733821619770357104118462841328980961748165053712132451172306308685472678076605136331839430723265311078885033770736202526816484888170136192054591009235177848262594856530465507336474898758557655115696838301332119077030771414169745330793930496116360489551494713672868356783405717025563660010630394027064606,
  198951689624651564123386695389785006972365678315511816569744502396054652035531664104533824132688183206678213945827427819109097506227480924901304700825435880871999994125613142043803068062666089540143048799709470257386452054010479040630278693965900737647942122635046703067733235420700602292089332895491281815091035680598675355833921392932521887220294956044746401162642494024682442788922865464730511084144305108136145,
  241430394833358928610978150335362824514400246454695080109078270147340651388281]

private def localReplay425_model : ClippedChartReplay 64 51 12 0 where
  core := ⟨⟨(55517/50000:ℚ),(2464893/1000000:ℚ),(10899/15625:ℚ),(1275789432679/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (153/103:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23783260669/1250000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(593173569551/2500000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9714320106527/10000000000000:ℚ),(83311603703/625000000000:ℚ),(47109316217/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2363598237947/2500000000000:ℚ),(330218347803/2500000000000:ℚ),(62012907593/500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3566872798957/5000000000000:ℚ),(3247067338237/5000000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(256563968967/312500000000:ℚ),(2170765929207/5000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7616258723/100000000000:ℚ),(354145787173/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2551578865357/10000000000000:ℚ),(111537061461/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2683739680831/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩],![⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(2277912577/156250000000:ℚ),(2277912577/156250000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(1207420411157/10000000000000:ℚ),(1207420411157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![]

private def localReplay425_tree : ClippedChartTree 51 12 0 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3178338252713906753839628288162717193124032232613498102129626259046551497338092772799062357388092584562716793671684808263773467740244143630552267274850946227694882613076678207642139946808180058363473978396397469284556597902564454025848959247093888 (-915176422186275039/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3151263795939521492779998382770246003725332558144280439310621714605265578376607396870076809164069848924312107753647020731772055112975063897905273233122299558293642400236019276455849383098737430754928201842964086028997674292613773497262474542600322 (-1814761107877503471189/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3164291715654005891781903724873326576507331797363140181552899145222918035161566934778186858916726676221989614657337409912802767266787431364617446168750725733575454276579579111533719854248055990444094587736757995137147535114539965771930342697595010 (-113891478840763074063/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3128529383059137192248804374336713264352331541559933670308194478101366148877816412486530285119586243648297165585613690455625590048624670903747725608101282223872511268724624110314200645133806131620821160104807472653695236478992031092872714437427328 (-450417182791207647/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3043853465934839370163286562514611029535856167689725899931311436004910308752781214151452615166536488473517121031577941068593389318617009600154939047806539507949065012371951163676321622049442437289928945140811536550385347369964020097216810208190594 (-175290527134806012273/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3046574380480493744127671488123221081430510279495807066712617576182774580831225817901074826595355282002461787559804131065764950569068401727008355531885065835507335407562903580020401081195832457862681661635940352840357894467331860326338773050261770 (-175447219549824399/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3135345005452138971941899288863130142843378511834831688030301514315552842123512491814126651583537892449502225542361231683790518175314725143570453236447645206185679072223404118989226671088300395392772502005286741091884395454075270670456331674177666 (-180559373811694521/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3179414694246982981054897287840127921449016639962017906615920480807273271600340372594189757539910789232023655959518663501349036764834985333977593924247804907814133145159629787710023448535926185339882486087701436413051887198226444559185674060263554 (-11443579663710165477/3125000000000000000:ℚ) true))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (61/20:ℚ) := by
  decide +kernel

private def localReplay425_directCaps : Array ℕ := #[558195057324974943106269, 763668998280638594709313, 577184214194395286496081, 519406328463313774466516, 548189068181398110761253, 602543425557628410259559, 706223729606770211993984, 538971424754789310179981, 759043982683738079232535, 570607408925041063450540, 434731629502350266070420, 591393073016075274111083, 533485950803542707420143, 715369730211702483085092, 575488448144137600342018, 943626696198523779421933, 459570495269365601224377, 445151157882637466797874, 634526386185502042885934, 849203632069440799957963, 429090223001687758739882, 395900349309444546931205, 338474808309768371438331, 669507266506665637576570, 942378118756033073789957, 492373759710979251121542, 476211584484554793816069, 467845535411223329408274, 581758193086564107449633, 1021521911255859978737809, 281305412698567293005300, 556037580505679176192975, 356323817127602324368796, 928288765215048223279350, 1159835632792189484300122, 271402265746451146525661, 1243370037902686800166321, 653424587487487179056918, 365390243116590637129626, 97130470359877389515382, 156552838047387051840081, 66289677018996327832104, 596422620981516887370136, 985749873772809203037190, 414069652030578652826937, 1273772524028332263963960, 457819656909241448482963, 1007351636222508092672312, 75220820250430356656400, 864848826720077091980431, 460555430931812621590144]

private def localReplay425_directCoeff (j : Fin 51) (i : Fin 3) : ℤ :=
  let code := localReplay425_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay425_directUpper (j : Fin 51) (i : Fin 3) : ℕ :=
  (localReplay425_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay425_directValid (j : Fin 51) : Prop :=
  (∀ i : Fin 3, (localReplay425_directCoeff j i).natAbs≤100000000 ∧
    (localReplay425_directCoeff j i).natAbs^153≤(100000000:ℕ)^50*(localReplay425_directUpper j i)^103) ∧
  localReplay425_directUpper j 0 + localReplay425_directUpper j 1 + localReplay425_directUpper j 2≤100000000

private theorem localReplay425_support_checked : ∀ j, localReplay425_directValid j := by
  decide +kernel

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed399Ordinary61d20To153d50ProjectionSupport16 (p : ℝ) (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(61/20 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay425_model p (61/20:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay425_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay425_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay425_support_checked j
      have power (i : Fin 3) :
          (localReplay425_directCoeff j i).natAbs^153 * (100000000:ℕ)^103 ≤
            (localReplay425_directUpper j i)^103 * (100000000:ℕ)^153 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^103) (h.1 i).2
        convert H using 1
        rw [show (153:ℕ)=50+103 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (153/50:ℝ)) (m := 153) (n := 103) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay425_directCoeff j) (localReplay425_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay425_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay425_tree.sound_of_rows hCore ranges localReplay425_tree_checked

theorem exclude300Mixed399Ordinary61d20To153d50Projection {p : ℝ} (hL : (61/20 : ℝ)≤p) (hU : p≤(153/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (399:Fin 409)).1 (representativePattern (399:Fin 409)).2) : False := by
  rw [show representativePattern (399:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(61/20 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary61d20To153d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(10899/15625 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(821631/1000000 : ℝ)=(2464893/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((55517/50000:ℚ):ℚ):ℝ) (((2464893/1000000:ℚ):ℚ):ℝ) (((10899/15625:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((55517/50000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((2464893/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((10899/15625:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(6275789432679/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)=(6275789432679/5000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(7168085924367/5000000000000 : ℝ) := by
    change (1:ℝ)+(((1275789432679/5000000000000:ℚ):ℚ):ℝ)+(((111537061461/625000000000:ℚ):ℚ):ℝ)=(7168085924367/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (61/20 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6275789432679/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(61/20:ℚ)) ⟨6275789432679, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7168085924367/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(61/20:ℚ)) ⟨7168085924367, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed399Ordinary61d20To153d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal.ProjectionCase399
end


section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
    (111379/100000 : ℝ)<cyclicRatio (153/50 : ℝ) (10729/12500 : ℝ) ∧
    scalarEnvelope (153/50 : ℝ) (204449/250000 : ℝ)<cyclicRatio (153/50 : ℝ) (10729/12500 : ℝ) ∧
    (698357/1000000 : ℝ)*(3:ℝ)^(1/(153/50 : ℝ))≤1 := by
  let v0 : ℝ := (153/50 : ℝ)
  have h0 : (⟨(153/50:ℚ), (153/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (153/50:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (10729/12500 : ℝ)
  have h8 : (⟨(10729/12500:ℚ), (10729/12500:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10729/12500:ℚ)
  let v10 : ℝ := (1771/12500 : ℝ)
  have h10 : (⟨(1771/12500:ℚ), (1771/12500:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/12500:ℚ)
  let v12 : ℝ := (14271/12500 : ℝ)
  have h12 : (⟨(14271/12500:ℚ), (14271/12500:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14271/12500:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (204449/250000 : ℝ)
  have h16 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (204449/250000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(3132828746077/5000000000000:ℚ), (6265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10729/12500:ℚ) (6265657492154,6265657492157)) (right:=powerIntervalFromScaled (10729/12500:ℚ) (6265657492154,6265657492157)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(2529322209/1000000000000:ℚ), (25293222093/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/12500:ℚ) (25293222090,25293222093)) (right:=powerIntervalFromScaled (1771/12500:ℚ) (25293222090,25293222093)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(10424657608411/1250000000000:ℚ), (83397260867291/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83397260867291)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(5403730046987/10000000000000:ℚ), (540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (5403730046987,5403730046990)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (5403730046987,5403730046990)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(13132828746077/5000000000000:ℚ), (26265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(2529322209/500000000000:ℚ), (25293222093/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(20861961827867/2500000000000:ℚ), (83447847311477/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(15403730046987/10000000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7701865023493/10000000000000:ℚ), (1540373004699/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13710553645793/10000000000000:ℚ), (3427638411449/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13132828746077/5000000000000:ℚ) (13710553645793,13710553645796)) (right:=powerIntervalFromScaled (26265657492157/10000000000000:ℚ) (13710553645793,13710553645796)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20003963713767/10000000000000:ℚ), (20003963713771/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20861961827867/2500000000000:ℚ) (20003963713767,20003963713770)) (right:=powerIntervalFromScaled (83447847311477/10000000000000:ℚ) (20003963713768,20003963713771)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9182053897031/10000000000000:ℚ), (1836410779407/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7701865023493/10000000000000:ℚ) (9182053897031,9182053897034)) (right:=powerIntervalFromScaled (1540373004699/2000000000000:ℚ) (9182053897032,9182053897035)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7295096985343/5000000000000:ℚ), (14590193970693/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14319306287399/10000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14319306287399,14319306287402)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16348065602197/10000000000000:ℚ), (8174032801101/5000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1362338800183/2500000000000:ℚ), (2724677600367/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3974569766847/10000000000000:ℚ), (79491395337/200000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5409806029307/10000000000000:ℚ), (2704903014657/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(163589220593/2000000000000:ℚ), (817946102969/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(120508604663/200000000000:ℚ), (6025430233153/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2227595666277/2000000000000:ℚ), (5568989165703/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(45551/250000:ℚ), (45551/250000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(163589220593/1000000000000:ℚ), (817946102969/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(1392237209599/1250000000000:ℚ), (696118604803/625000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2227595666277/2000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(696118604803/625000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7159653143701/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(10729/12500 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num] using ((by norm_num : (111379/100000 : ℝ)<(2227595666277/2000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (696118604803/625000000000 : ℝ)<(2227595666277/2000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(698357/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (153/50 : ℝ)≤p) (hb : p≤(307/100 : ℝ)) :
    0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (10729/12500 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (10729/12500 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (10729/12500 : ℝ) := by
  have hpI : (⟨(153/50:ℚ), (307/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (10729/12500 : ℝ)
  have h6 : (⟨(10729/12500:ℚ), (10729/12500:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (10729/12500:ℚ)
  let v8 : ℝ := (1771/12500 : ℝ)
  have h8 : (⟨(1771/12500:ℚ), (1771/12500:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1771/12500:ℚ)
  let v10 : ℝ := (14271/12500 : ℝ)
  have h10 : (⟨(14271/12500:ℚ), (14271/12500:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14271/12500:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/307:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (204449/250000 : ℝ)
  have h14 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (204449/250000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (50/153 : ℝ)
  have h18 : (⟨(50/153:ℚ), (50/153:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50/153:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/46971:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(204449/250000:ℚ), (204449/250000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3128046118271/5000000000000:ℚ), (6265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10729/12500:ℚ) (6256092236542,6265657492157)) (right:=powerIntervalFromScaled (10729/12500:ℚ) (6256092236542,6265657492157)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(12401872073/5000000000000:ℚ), (25293222093/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1771/12500:ℚ) (24803744146,25293222093)) (right:=powerIntervalFromScaled (1771/12500:ℚ) (24803744146,25293222093)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(10424657608411/1250000000000:ℚ), (83977334689847/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83397260867288,83977334689847)) (right:=powerIntervalFromScaled (2:ℚ) (83397260867288,83977334689847)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5392871780669/10000000000000:ℚ), (540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (5392871780669,5403730046990)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (5392871780669,5403730046990)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13128046118271/5000000000000:ℚ), (26265657492157/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(12401872073/2500000000000:ℚ), (25293222093/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(4172343417779/500000000000:ℚ), (84027921134033/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15392871780669/10000000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(3848217945167/5000000000000:ℚ), (1540373004699/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13694842198259/10000000000000:ℚ), (3427638411449/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13128046118271/5000000000000:ℚ) (13694842198259,13708921739893)) (right:=powerIntervalFromScaled (26265657492157/10000000000000:ℚ) (13696467117628,13710553645796)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(798350415723/400000000000:ℚ), (5012325088343/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (4172343417779/500000000000:ℚ) (19958760393075,20003887022782)) (right:=powerIntervalFromScaled (84027921134033/10000000000000:ℚ) (20003923516734,20049300353372)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4589969093667/5000000000000:ℚ), (4592303254581/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3848217945167/5000000000000:ℚ) (9179938187334,9182497103983)) (right:=powerIntervalFromScaled (1540373004699/2000000000000:ℚ) (9182053897032,9184606509162)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14557224243963/10000000000000:ℚ), (3660009378553/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(2860514049447/2000000000000:ℚ), (7159653143701/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14302570247235,14319306287402)) (right:=powerIntervalFromScaled (3:ℚ) (14302570247235,14319306287402)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16328958399863/10000000000000:ℚ), (8174032801101/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5442986133287/10000000000000:ℚ), (2724677600367/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(1984962195511/5000000000000:ℚ), (3979129603573/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(1339990621447/2500000000000:ℚ), (5442775756037/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(407696745419/5000000000000:ℚ), (410030906333/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1527782886537/10000000000000:ℚ), (-190972860817/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨10729, 6250, -1⟩ ⟨10729, 6250, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-478628214471/5000000000000:ℚ), (-955795065557/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-734694309213/2500000000000:ℚ), (-731183225151/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1119274418439/10000000000000:ℚ), (-556759887217/5000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(386125181727/400000000000:ℚ), (9656771941143/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13128046118271, 10000000000000, 1⟩ ⟨26265657492157, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-5388023179791/5000000000000:ℚ), (-10766649317609/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4885460713769/2500000000000:ℚ), (-781673714203/400000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3542, 3125, -3⟩ ⟨3542, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-6178452143/1250000000000:ℚ), (-48471087031/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-6178452143/625000000000:ℚ), (-48471087031/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(57806576236579/10000000000000:ℚ), (58208652771211/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(57707721002291/10000000000000:ℚ), (58111710597149/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(17658562626701/1000000000000:ℚ), (2787546117707/156250000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(4203022611623/2000000000000:ℚ), (21379226692253/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(10608125146073/5000000000000:ℚ), (21285640450713/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨4172343417779, 4000000000000, 3⟩ ⟨84027921134033, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-135263696299/5000000000000:ℚ), (162976400107/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(210076527099/10000000000000:ℚ), (219473569073/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(83398792891/10000000000000:ℚ), (87331377591/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(357611521/80000000000:ℚ), (4753251047/1000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6020870396427/10000000000000:ℚ), (3015037804489/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(4382358025231/5000000000000:ℚ), (4414026656449/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10496121925011/10000000000000:ℚ), (10939022759689/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(73596422643/80000000000:ℚ), (4828513805677/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(18488508541/20000000000:ℚ), (303267503807/312500000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(574583956981/2000000000000:ℚ), (2962380793051/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15602744745349/5000000000000:ℚ), (33779432940711/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-40228472447/200000000000:ℚ), (-2011423622349/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨204449, 125000, -1⟩ ⟨204449, 125000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-271729756633/2500000000000:ℚ), (-1084734969193/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-1668420705727/5000000000000:ℚ), (-331928900573/1000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(103/50:ℚ), (207/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6594397356639/10000000000000:ℚ), (6607674832097/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (204449/250000:ℚ) (6594397356639,6607674832097)) (right:=powerIntervalFromScaled (204449/250000:ℚ) (6594397356639,6607674832097)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-1668420705727/5000000000000:ℚ), (-331928900573/1000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(3848217945167/2500000000000:ℚ), (1540373004699/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2167783542279/10000000000000:ℚ), (-269357567583/1250000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2618277426777/10000000000000:ℚ), (-163201614137/625000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨3848217945167, 2500000000000, -1⟩ ⟨1540373004699, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(443442283913/10000000000000:ℚ), (463416886113/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(45551/250000:ℚ), (45551/250000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(334524291497/2000000000000:ℚ), (418368011099/2500000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(37085553961/5000000000000:ℚ), (38775760191/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(37085553961/5000000000000:ℚ), (38775760191/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(6648665449/1000000000000:ℚ), (3362506883/500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(6648665449/500000000000:ℚ), (3362506883/250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1102913845277/2000000000000:ℚ), (2916055897867/5000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (204449/250000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3660009378553/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4592303254581/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15602744745349/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(2916055897867/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(204449/250000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3660009378553/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4592303254581/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15602744745349/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(10729/12500 : ℝ)|=(1771/12500 : ℝ) by norm_num, show |(2:ℝ)-(10729/12500 : ℝ)|=(14271/12500 : ℝ) by norm_num, show (1:ℝ)/(153/50 : ℝ)=(50/153 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (2916055897867/5000000000000 : ℝ)≤(15602744745349/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary153d50To307d100 (p : ℝ) (ha : (153/50 : ℝ)≤p) (hb : p≤(307/100 : ℝ)) :
    1<affineFrameK (153/50 : ℝ) (111379/100000 : ℝ) (0 : ℝ) p ∧ affineFrameK (153/50 : ℝ) (111379/100000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (698357/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (153/50 : ℝ) (307/100 : ℝ),
      0<affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (10729/12500 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (10729/12500 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (153/50 : ℝ) (204449/250000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (10729/12500 : ℝ) := by
    intro x hx
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(153/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(698357/1000000 : ℝ))).trans localReplay426_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[907280986513882316586255088269426283733038892567577959080632296989359097597112579120977982478946254425132736086536709346897846786780491966739665590801917188364875330917495004589356431044936318032454719843243725169925841232835074294374262920246494175529000566847436743787730322719783307752181304890604469963553815710748932740062470309918056031987064981062144053848531118933292826444421989872834400265830337362736700,
  671208111035577663279686441446600885205853389903782472123576182043916238922917612402733192835427175235817603517551307831029629838273927089537293393355602724393377328008795943255909637818806094866624151884023869391237812209527426268180359783440844604319965101837211425975131830127284762637537297839017219551387367956237577447455902514916187318396818826827154371396633662440935401615504430013645364269478523618812278,
  53861576355875155180748657099472992261397148825876820993574855929941901657945804777367539826586238937416224082772614268050328915369450005047435301530773479721534953198766467377264342153664517609894644513513712660002484959983864638493]

private def localReplay428_model : ClippedChartReplay 64 41 14 1 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (307/207:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(327292992139/2500000000000:ℚ),(-3659607183/39062500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(327292992139/2500000000000:ℚ),(153692650769/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4215687711897/5000000000000:ℚ),(2055442521387/5000000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(60234620231/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2055442521387/5000000000000:ℚ),(-1327686095283/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(2055442521387/5000000000000:ℚ),(153610733991/500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 41 14 1 :=
  .split 0 true
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 2 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3196785991862684483962126391528300759771919766614852624558917178005957926525644339677602879858647507213272670009108825525717480952741037553646834737533912773678375819540823588286860079261387799462294463374545512364192154784464291121877118492827904 (-92048830907432911863/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3095813864215331334881392864552799382588999323288897047345102853986433437062760314199781005772930302834614290862026194309952265444375307337642281428324495941533744694058057924549841136403802134120538891877303023572361740372352538717787102984134786 (-17828283845311491/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3183250990488125135874384619952540011188754204920769713154592252504407577481277175811379131768093594428293159530608616790055666708455479786602408902105239394789001372071115152171262570778482717237681120021374265708793812111031319980151418908803332 (-73327280838312614463/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2983666717410960354200502448703439007419194213607911189075060171609597092512554075859933889164851176312960992597348692431239394549959802425914138640292650163835497601811947863526826773214850286198622497137442094974065115310729398984084713006596224 (-171824472872461179/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3034460161071834363173183380918435743042047199639391472706921300765167700023861596500894502593819242107045888434470976360850550965929759076935983816056712818964252718023710312982643832267441748410503463752281351596035010216721894732397604984135944 (-873747896493866730489/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3193742954916673304855807922701727012992611254493570515967424313430786004940144585901160993917043704469450519074971433074777162768266099076664247343665123869965414428536120020026263342465789268229082055364660336656097783387824769731287016932716808 (-367844830035477775299/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3125930394199265524146260421538372400886791538860409813441100982035013623301806624905818150532959220187363190441651762061267682731465580468222387287859386891143689289105879027724195624242302243167012164248778086994844301297415452576076268096827522 (-90008600789060243157/25000000000000000000:ℚ) true))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay428_directCaps : Array ℕ := #[546058578538686934845033, 701884438585670411651825, 584145914457552682248246, 568333307784122119136142, 661267860842732422667641, 629296950844614963066564, 454092478314422211740254, 669774475617756643781592, 700714889734050615789815, 1069472345793894227376466, 182848641937105130322547, 859386737557170718584256, 411305025418964269439309, 874035488009784447286640, 653950429562717058648207, 600479858713197666934864, 600479858713197666934864, 458570357057060405429203, 472287560168730753957567, 567389244801223970689796, 752478471257596935119339, 469709109631541343746380, 248898001963616237819119, 188188614605936689723203, 347264849170340416696088, 775242635141859126343901, 342169799053388302898239, 1198789550171844048434556, 67041099867986265356519, 923746885566124267944704, 1166406778132937979389635, 52764408486323475718065, 855393088954256186487484, 467987756657158798094637, 1313803110650265056732324, 377503683977080485872013, 918873073928665734124155, 310330072340356492474675, 97302631244921670155141, 83929761948710597827657, 560538763880309005821407]

private def localReplay428_directCoeff (j : Fin 41) (i : Fin 3) : ℤ :=
  let code := localReplay428_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay428_directUpper (j : Fin 41) (i : Fin 3) : ℕ :=
  (localReplay428_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay428_directValid (j : Fin 41) : Prop :=
  (∀ i : Fin 3, (localReplay428_directCoeff j i).natAbs≤100000000 ∧
    (localReplay428_directCoeff j i).natAbs^307≤(100000000:ℕ)^100*(localReplay428_directUpper j i)^207) ∧
  localReplay428_directUpper j 0 + localReplay428_directUpper j 1 + localReplay428_directUpper j 2≤100000000

private theorem localReplay428_support_checked : ∀ j, localReplay428_directValid j := by
  decide +kernel

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed397Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay428_model p (153/50:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay428_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay428_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay428_support_checked j
      have power (i : Fin 3) :
          (localReplay428_directCoeff j i).natAbs^307 * (100000000:ℕ)^207 ≤
            (localReplay428_directUpper j i)^207 * (100000000:ℕ)^307 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^207) (h.1 i).2
        convert H using 1
        rw [show (307:ℕ)=100+207 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (307/100:ℝ)) (m := 307) (n := 207) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay428_directCoeff j) (localReplay428_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay428_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay428_tree.sound_of_rows hCore ranges localReplay428_tree_checked

theorem exclude300Mixed397Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (397:Fin 409)).1 (representativePattern (397:Fin 409)).2) : False := by
  rw [show representativePattern (397:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(153/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(307/100 : ℝ))≤(((10487656032001/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(307/100 : ℝ)=(72100/1663633 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10487656032001/10000000000000:ℚ)) (p:=(72100/1663633:ℚ)) ⟨3, 2, 1⟩ ⟨10487656032001, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed397Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(307/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase397

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase399

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[276460931532980216234257348944064943845436872693573207375430570033810903655668513732942282421736323104631316020992317516646197852827359702632525381404668990778888023610726385364534148669216503267939458952179353798217985237280803540367681370489149103929720761484240622688245400852175934217945218453365233942213317419182094115179612582626219131974511316309435127070740790733631782708186298769809776107015768510914933,
  67897118860057552140314333177950070637266979966118687626235989503315952316505886500916629275124231205505018109695896183099940766411978779339430442918145678269026201648464326741574699749946203546314221249503047184680566669594003037722037907834282452725221612843345266722971005440630217194440653783040656559141268782418310205707358051450772730047966945093472336349044594284222085259086768791274212425004406502963518,
  174421977068677503283258713847691225902714007655033715459481237474266602041147923783919188748585344941842927700482083395495316363412190990479417404441556672249106991239584838922929613808054171811317542924315915833965610018135929759878247932162690255245113735691989944586265304505857767332771125395717734154557881358511185584879908615109323216595151215062303160609088743495176823949022730902937087391385136621071528,
  232323977036141934286322270163247834022314327879816981994453959636995184126032]

private def localReplay428_model : ClippedChartReplay 64 51 11 1 where
  core := ⟨⟨(111379/100000:ℚ),(613347/250000:ℚ),(698357/1000000:ℚ),(317782558321/1250000000000:ℚ),(888522910417/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (307/207:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(377020252023/5000000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23380556947/1250000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(73545159393/312500000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4858250987883/5000000000000:ℚ),(330259138129/2500000000000:ℚ),(46317018533/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9458399838751/10000000000000:ℚ),(327292992139/2500000000000:ℚ),(153692650769/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2145551285221/2000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(892025820601/1250000000000:ℚ),(202550855451/312500000000:ℚ),(350736174081/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(205294500937/250000000000:ℚ),(135327513409/312500000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2542260466567/10000000000000:ℚ),(888522910417/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩],![⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(143779320411/10000000000000:ℚ),(143779320411/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1199080149157/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1199080149157/10000000000000:ℚ),(1199080149157/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 51 11 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3196853323180297618660033660003648728221302267524764537769333158738850622004882563284423357233779908257755407615965297262839549198969973103052436390234306069995456154416528537015615539184625304599478999833900488136673233152057678399030341485985922 (-115063462501400828751/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3171979285121831924952314919683017543427935876152169531598930712964020720787568968688174265624600751481328442040316229023063976179991830819596897253122121339045631159402028950769684612342902639312036825128814343471117976535102783601443849692278914 (-365338164712421879601/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3178653342442791495425224120079287761429252339440384561663282053793192442340880794744805189276605618775259544091944838320990903337648174860387707602306766945225201272415789476183238026155016082791582193590460031269462450306116450870298932891684994 (-1830534272501971827/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3145140110278588761318083994194405006195696864814645978532647146072238771376661810208933163918318812108450458621585020207382050118340916628649346948077802956317735679681476878608722267058986090865810771981213058151475952808453570724879119715197056 (-1811234566255264389/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3073731275792691613155221337018718288919605147498331718377079060017787292025968409413984020296205316707374159009945461844930814039313601081529345738746316717485060697877620605402205596877746884445666771261709975039178739843615940893029805071536256 (-885055711674149949/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3048421654900784354096759972730082559647028847964407119213712751633819804339152440264652991031478636679353614978250884394204688773297772195496813297056370713807063018323819891249690626259889072116085900356619573241154196921928155189275265056526466 (-54860499695005267491/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3143315548782460584122597653029743457769479786705022959859717139387849100772470416909741873062418819044892945423545812022988707824520534411341026657751029957804267941485855773899190768009477801894801390752046307160325737459475281281665746267984002 (-56568246776911149/15625000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3197123638234142934052560842582701850550289628609460294637250741074730109102422323756710359483204411000215622695369646251803979764054473120035124920986667527661681193823107801647986127730408909352320207233293906502160474796830988126325508544626818 (-920585532574813983/250000000000000000:ℚ) true))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (153/50:ℚ) := by
  decide +kernel

private def localReplay428_directCaps : Array ℕ := #[600479858713197666934864, 467381448425881863763011, 523620959667699899496912, 622486823358987319086573, 495909932841115825103256, 725363145331333627048617, 532756817410317231102673, 570263172321979020113623, 510492858115303531798591, 762122048936791117581105, 580864555272816126612469, 515830759581178452287793, 449593760655711448907187, 626702194084884186944788, 543540289187697221529775, 742282917152350918889539, 592095075327464338609484, 188130780872722329305589, 577315197584243708322846, 1218740280171297094561590, 411695195539441918875912, 475425994275173716418729, 680861364809848625110149, 912316104613152464381184, 841308065276263082381395, 402743785097812178694116, 349901971704719352648977, 695225900441129744969521, 956396419249398207941078, 704321533210316173172678, 468173253498703801562718, 1514218103078318774648044, 1264629892589728364359999, 376302181512809816470417, 996923500565793377338189, 579713847088361529929477, 922419331911036267024068, 931153672552024168716834, 525480404898680291404947, 311945599931236435905468, 97134955951515415428853, 161952095516468057934632, 63033412198177555668885, 386960089676875017111068, 603591721082691469821722, 129036385602807984709326, 477174542768252617563533, 1097820774170203146386246, 1240785223868363847079758, 64996352196744953340644, 374017701809256196372739]

private def localReplay428_directCoeff (j : Fin 51) (i : Fin 3) : ℤ :=
  let code := localReplay428_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay428_directUpper (j : Fin 51) (i : Fin 3) : ℕ :=
  (localReplay428_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay428_directValid (j : Fin 51) : Prop :=
  (∀ i : Fin 3, (localReplay428_directCoeff j i).natAbs≤100000000 ∧
    (localReplay428_directCoeff j i).natAbs^307≤(100000000:ℕ)^100*(localReplay428_directUpper j i)^207) ∧
  localReplay428_directUpper j 0 + localReplay428_directUpper j 1 + localReplay428_directUpper j 2≤100000000

private theorem localReplay428_support_checked : ∀ j, localReplay428_directValid j := by
  decide +kernel

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed399Ordinary153d50To307d100ProjectionSupport16 (p : ℝ) (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(153/50 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay428_model p (153/50:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay428_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay428_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay428_support_checked j
      have power (i : Fin 3) :
          (localReplay428_directCoeff j i).natAbs^307 * (100000000:ℕ)^207 ≤
            (localReplay428_directUpper j i)^207 * (100000000:ℕ)^307 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^207) (h.1 i).2
        convert H using 1
        rw [show (307:ℕ)=100+207 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (307/100:ℝ)) (m := 307) (n := 207) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay428_directCoeff j) (localReplay428_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay428_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay428_tree.sound_of_rows hCore ranges localReplay428_tree_checked

theorem exclude300Mixed399Ordinary153d50To307d100Projection {p : ℝ} (hL : (153/50 : ℝ)≤p) (hU : p≤(307/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (399:Fin 409)).1 (representativePattern (399:Fin 409)).2) : False := by
  rw [show representativePattern (399:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(153/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary153d50To307d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(698357/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(204449/250000 : ℝ)=(613347/250000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((111379/100000:ℚ):ℚ):ℝ) (((613347/250000:ℚ):ℚ):ℝ) (((698357/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((111379/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((613347/250000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((698357/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(1567782558321/1250000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)=(1567782558321/1250000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(7159653143701/5000000000000 : ℝ) := by
    change (1:ℝ)+(((317782558321/1250000000000:ℚ):ℚ):ℝ)+(((888522910417/5000000000000:ℚ):ℚ):ℝ)=(7159653143701/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (153/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1567782558321/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(153/50:ℚ)) ⟨1567782558321, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7159653143701/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(153/50:ℚ)) ⟨7159653143701, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(153/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(307/100 : ℝ))≤(((10487656032001/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(307/100 : ℝ)=(72100/1663633 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10487656032001/10000000000000:ℚ)) (p:=(72100/1663633:ℚ)) ⟨3, 2, 1⟩ ⟨10487656032001, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed399Ordinary153d50To307d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(-10487656032001/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10487656032001/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(307/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10487656032001/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase399
end


section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay429_anchorFacts :
    (4469/4000 : ℝ)<cyclicRatio (307/100 : ℝ) (21393/25000 : ℝ) ∧
    scalarEnvelope (307/100 : ℝ) (407011/500000 : ℝ)<cyclicRatio (307/100 : ℝ) (21393/25000 : ℝ) ∧
    (27967/40000 : ℝ)*(3:ℝ)^(1/(307/100 : ℝ))≤1 := by
  let v0 : ℝ := (307/100 : ℝ)
  have h0 : (⟨(307/100:ℚ), (307/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (307/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21393/25000 : ℝ)
  have h8 : (⟨(21393/25000:ℚ), (21393/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21393/25000:ℚ)
  let v10 : ℝ := (3607/25000 : ℝ)
  have h10 : (⟨(3607/25000:ℚ), (3607/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3607/25000:ℚ)
  let v12 : ℝ := (28607/25000 : ℝ)
  have h12 : (⟨(28607/25000:ℚ), (28607/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28607/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/307:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (407011/500000 : ℝ)
  have h16 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407011/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6198095524471/10000000000000:ℚ), (3099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21393/25000:ℚ) (6198095524471,6198095524474)) (right:=powerIntervalFromScaled (21393/25000:ℚ) (6198095524471,6198095524474)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(26227858397/10000000000000:ℚ), (32784823/12500000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3607/25000:ℚ) (26227858397,26227858400)) (right:=powerIntervalFromScaled (3607/25000:ℚ) (26227858397,26227858400)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(20994333672461/2500000000000:ℚ), (83977334689847/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83977334689844,83977334689847)) (right:=powerIntervalFromScaled (2:ℚ) (83977334689844,83977334689847)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(1329208059469/2500000000000:ℚ), (5316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (5316832237876,5316832237879)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (5316832237876,5316832237879)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26198095524471/10000000000000:ℚ), (13099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(26227858397/5000000000000:ℚ), (32784823/6250000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(42014895203319/5000000000000:ℚ), (84029790406647/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(3829208059469/2500000000000:ℚ), (15316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(3829208059469/5000000000000:ℚ), (382920805947/500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(342124532979/250000000000:ℚ), (13684981319163/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26198095524471/10000000000000:ℚ) (13684981319160,13684981319163)) (right:=powerIntervalFromScaled (13099047762237/5000000000000:ℚ) (13684981319160,13684981319163)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5001017117047/2500000000000:ℚ), (20004068468191/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42014895203319/5000000000000:ℚ) (20004068468188,20004068468191)) (right:=powerIntervalFromScaled (84029790406647/10000000000000:ℚ) (20004068468188,20004068468191)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(916769692577/1000000000000:ℚ), (4583848462887/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3829208059469/5000000000000:ℚ) (9167696925770,9167696925773)) (right:=powerIntervalFromScaled (382920805947/500000000000:ℚ) (9167696925771,9167696925774)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(2923506872483/2000000000000:ℚ), (14617534362421/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(2860514049447/2000000000000:ℚ), (7151285123619/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14302570247235,14302570247238)) (right:=powerIntervalFromScaled (3:ℚ) (14302570247235,14302570247238)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(8183072541253/5000000000000:ℚ), (1636614508251/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(681922711771/1250000000000:ℚ), (545538169417/1000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(199320027077/500000000000:ℚ), (3986400541543/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5382465637579/10000000000000:ℚ), (1076493127517/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(416151537113/5000000000000:ℚ), (83230307423/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6013599458457/10000000000000:ℚ), (300679972923/500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2234514760843/2000000000000:ℚ), (5586286902117/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(92989/500000:ℚ), (92989/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(416151537113/2500000000000:ℚ), (83230307423/500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(5586246337371/5000000000000:ℚ), (2793123168699/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2234514760843/2000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2793123168699/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(7151285123619/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21393/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num] using ((by norm_num : (4469/4000 : ℝ)<(2234514760843/2000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2793123168699/2500000000000 : ℝ)<(2234514760843/2000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay429_rateCell0 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
    0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21393/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21393/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21393/25000 : ℝ) := by
  have hpI : (⟨(307/100:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21393/25000 : ℝ)
  have h6 : (⟨(21393/25000:ℚ), (21393/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21393/25000:ℚ)
  let v8 : ℝ := (3607/25000 : ℝ)
  have h8 : (⟨(3607/25000:ℚ), (3607/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3607/25000:ℚ)
  let v10 : ℝ := (28607/25000 : ℝ)
  have h10 : (⟨(28607/25000:ℚ), (28607/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28607/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(25/77:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (407011/500000 : ℝ)
  have h14 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (407011/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/307 : ℝ)
  have h18 : (⟨(100/307:ℚ), (100/307:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/307:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23639:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(407011/500000:ℚ), (407011/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3094222831991/5000000000000:ℚ), (3099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21393/25000:ℚ) (6188445663982,6198095524474)) (right:=powerIntervalFromScaled (21393/25000:ℚ) (6188445663982,6198095524474)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(25724970867/10000000000000:ℚ), (32784823/12500000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3607/25000:ℚ) (25724970867,26227858400)) (right:=powerIntervalFromScaled (3607/25000:ℚ) (25724970867,26227858400)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(20994333672461/2500000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (83977334689844,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (83977334689844,84561443244912)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5305903152691/10000000000000:ℚ), (5316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (5305903152691,5316832237879)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (5305903152691,5316832237879)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13094222831991/5000000000000:ℚ), (13099047762237/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(25724970867/5000000000000:ℚ), (32784823/6250000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(42014392315789/5000000000000:ℚ), (5288368685107/625000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15305903152691/10000000000000:ℚ), (15316832237879/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1530590315269/2000000000000:ℚ), (382920805947/500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(854338400653/625000000000:ℚ), (13684981319163/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13094222831991/5000000000000:ℚ) (13669414410448,13683339175739)) (right:=powerIntervalFromScaled (13099047762237/5000000000000:ℚ) (13671049556227,13684981319163)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19959009629047/10000000000000:ℚ), (20049256687283/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (42014392315789/5000000000000:ℚ) (19959009629047,20003990476328)) (right:=powerIntervalFromScaled (5288368685107/625000000000:ℚ) (20004027251691,20049256687283)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(3580299079/3906250000:ℚ), (4585141930439/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1530590315269/2000000000000:ℚ) (9165565642240,9168158896845)) (right:=powerIntervalFromScaled (382920805947/500000000000:ℚ) (9167696925771,9170283860878)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14584608603811/10000000000000:ℚ), (3666809726677/2500000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14285962253249/10000000000000:ℚ), (7151285123619/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14302570247238)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14302570247238)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(16347140887147/10000000000000:ℚ), (1636614508251/1000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2724523481191/5000000000000:ℚ), (545538169417/1000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(1990885787601/5000000000000:ℚ), (3990940306851/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(1333190273323/2500000000000:ℚ), (5415391396189/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(414858069561/5000000000000:ℚ), (325950921/3906250000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-77906029577/500000000000:ℚ), (-1558120591539/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21393, 12500, -1⟩ ⟨21393, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-482869013251/5000000000000:ℚ), (-964234461867/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2974473121627/10000000000000:ℚ), (-2960199797931/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1135795976513/10000000000000:ℚ), (-1129929385579/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(96273321531/100000000000:ℚ), (4815508126127/5000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13094222831991, 10000000000000, 1⟩ ⟨13099047762237, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10766812228767/10000000000000:ℚ), (-10757261538679/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4839998557367/2500000000000:ℚ), (-19359994229467/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3607, 3125, -3⟩ ⟨3607, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-6347139841/1250000000000:ℚ), (-49803528753/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-6347139841/625000000000:ℚ), (-49803528753/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(18190203991/3125000000:ℚ), (3663345373081/625000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(3631693658359/625000000000:ℚ), (5851391891179/1000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(89194396249297/5000000000000:ℚ), (90111435124157/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(527067050117/250000000000:ℚ), (4289550801871/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(21285743213353/10000000000000:ℚ), (5338783626129/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨42014392315789, 40000000000000, 3⟩ ⟨5288368685107, 5000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-68113124959/2500000000000:ℚ), (81005398001/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(109655328957/5000000000000:ℚ), (228861348003/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(43662247191/5000000000000:ℚ), (91337197843/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(46568066613/10000000000000:ℚ), (3091416721/625000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6009059693149/10000000000000:ℚ), (3009114212399/5000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8763978370151/10000000000000:ℚ), (4413539705083/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10484809038843/10000000000000:ℚ), (10928823024769/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4594431981579/5000000000000:ℚ), (9646958869929/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9235432029771/10000000000000:ℚ), (1939284307493/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(710958521953/2500000000000:ℚ), (183290399837/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(31491802209717/10000000000000:ℚ), (17048149150159/5000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1028839431589/5000000000000:ℚ), (-2057678863177/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨407011, 250000, -1⟩ ⟨407011, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-218806666299/2000000000000:ℚ), (-218356895347/2000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-673924532201/2000000000000:ℚ), (-418972292947/1250000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(207/100:ℚ), (52/25:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(130362647513/200000000000:ℚ), (1632889601841/2500000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (407011/500000:ℚ) (6518132375650,6531558407364)) (right:=powerIntervalFromScaled (407011/500000:ℚ) (6518132375650,6531558407364)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-673924532201/2000000000000:ℚ), (-418972292947/1250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1530590315269/1000000000000:ℚ), (382920805947/250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2201518347131/10000000000000:ℚ), (-27353716907/125000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-534987385189/2000000000000:ℚ), (-2667799036063/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1530590315269, 1000000000000, -1⟩ ⟨382920805947, 250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(116570172233/2500000000000:ℚ), (97327914677/2000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(92989/500000:ℚ), (92989/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(426148391753/2500000000000:ℚ), (1705471051879/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(79481906277/10000000000000:ℚ), (82994970511/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(79481906277/10000000000000:ℚ), (82994970511/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(68842887151/10000000000000:ℚ), (34814034871/5000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(68842887151/5000000000000:ℚ), (34814034871/2500000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1426901294469/2500000000000:ℚ), (15069634269/25000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (407011/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(3666809726677/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4585141930439/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (31491802209717/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(15069634269/25000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(407011/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (3666809726677/2500000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4585141930439/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(31491802209717/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21393/25000 : ℝ)|=(3607/25000 : ℝ) by norm_num, show |(2:ℝ)-(21393/25000 : ℝ)|=(28607/25000 : ℝ) by norm_num, show (1:ℝ)/(307/100 : ℝ)=(100/307 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (15069634269/25000000000 : ℝ)≤(31491802209717/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary307d100To77d25 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
    1<affineFrameK (307/100 : ℝ) (4469/4000 : ℝ) (0 : ℝ) p ∧ affineFrameK (307/100 : ℝ) (4469/4000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (27967/40000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (307/100 : ℝ) (77/25 : ℝ),
      0<affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21393/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21393/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (307/100 : ℝ) (407011/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21393/25000 : ℝ) := by
    intro x hx
    exact localReplay429_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay429_anchorFacts.1 localReplay429_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(307/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))).trans localReplay429_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[774247735681756280136694384529806412294283066767652685794552854637687348031540372752859015959611985509950863695365957202964563144774737227166194813116136295478573538214853345510649699264368877624155321480150289937447290209866780269133487295666005936295607810133098611123848467220943337306301693236216056512755964273348597849753081431536819335180986420702777962583566290429641511262070874470465888802018337471989515,
  862508933913879295731471628860895669164628667350951214988239998770436691775454308204721158518306872924976775121768651873754042157859493167335234130680137667928808574520644849349166100599192354820834436289270439390745761977043556494102355225714786577865541753753962896110417604631642929061572557874300372679018585671518021764509486286245267375184182965874298576697498302954150147497878497994845462496319917819679877,
  116322191673108744042433701424659630444529122445496309118043379671191692451044087557465812089958838395890242659918064660050516340260781197563383370262714334]

private def localReplay431_model : ClippedChartReplay 64 38 10 1 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (77/52:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(8109847983/62500000000:ℚ),(-58221417107/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(8109847983/62500000000:ℚ),(152364919903/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10720632010019/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 38 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3214816407076916942480516049049493196027854203605138226343313407736222073046203962036899403508723938415923982859228560500777306464839234918386226296559445817434345651794307271596964724585828550054351468075000242158199774704897943298660444576272640 (-1851360075737841098229/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3116230412766211207909433291882072503773584591537254633133054823114562692705238475727999728921666065031437614080003522634367774866637337333821528055033442418779431356470424757503217559836006148928914130299478879955994344095097382951540785728880770 (-71783439399386109/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2981505551420628171017062617541745060080484866343510711155478328230358499003467948775232747675104456167559290284548415332953006292644073575754422845163133211756560353387182404326606665535339806500922052448368416331569356950792078644601086042206338 (-8585000667566661/2500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202576563318219473623001524524638860791234897982705993848809095468472878871292845929959224064726654349433413334652776585640897564827905609356962102576884933155869585812473936141490682037903914345017808783421407806187982288147406948877849423806721 (-1844311283242982655057/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3045896430950576396547482674740918630397413526077731199677009767209912141367265638159658097050316797621811939009505703867167979879923746440539398811512215648202966074427174680131490269374361176491712267623289624972493212542355891719206631752106241 (-438520437334435905159/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3207074790226481141141137936958652818533377863237427533178350231440244177284162060029972489909411375412233652136719798989497676173377870756424157153514048236201094757756244745941341276942778421736389570913519646291904534542236576931005087996477697 (-14775214001114103/4000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3140252169183042153192218990140837086233999367914757972978589189669776981446156369513092497755818469868884430803812291631099260523281146791481539599754222732676029784220747440559034430206379399002309406738645028535725752251961039936131316020945024 (-904209847837378423983/250000000000000000000:ℚ) true))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay431_directCaps : Array ℕ := #[532330793540405475903394, 516464488894557387652028, 679031246642428922152380, 714854949474346057137455, 624904589912493694103666, 634087934034216843673765, 466678670067897812021268, 668094076729547137224283, 336528572229806207077632, 1072517625856579114178387, 177377200788205795679345, 915432123795981463934038, 769564371089521334133745, 641744431729981613766272, 600479858713197666934864, 245397480105585978111537, 810793185933787555172424, 347850316359637991676121, 875574548422462138257016, 600479858713197666934864, 779574900524280833494496, 576156748266602780652713, 453796235442813452683243, 478508454556774758019821, 573529758601544483040703, 585890302160396010470295, 63258562610252856578677, 1157762965359792776168052, 1007013110878922194083751, 51126773578439297304547, 871899340005518561939274, 470508619528690528967890, 1308238390967233638215039, 331862070380122966295579, 103566363674067972765970, 1204455636963953760485926, 84098016435860844799028, 562314046848314354758493]

private def localReplay431_directCoeff (j : Fin 38) (i : Fin 3) : ℤ :=
  let code := localReplay431_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay431_directUpper (j : Fin 38) (i : Fin 3) : ℕ :=
  (localReplay431_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay431_directValid (j : Fin 38) : Prop :=
  (∀ i : Fin 3, (localReplay431_directCoeff j i).natAbs≤100000000 ∧
    (localReplay431_directCoeff j i).natAbs^77≤(100000000:ℕ)^25*(localReplay431_directUpper j i)^52) ∧
  localReplay431_directUpper j 0 + localReplay431_directUpper j 1 + localReplay431_directUpper j 2≤100000000

private theorem localReplay431_support_checked : ∀ j, localReplay431_directValid j := by
  decide +kernel

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed397Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay431_model p (307/100:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay431_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay431_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay431_support_checked j
      have power (i : Fin 3) :
          (localReplay431_directCoeff j i).natAbs^77 * (100000000:ℕ)^52 ≤
            (localReplay431_directUpper j i)^52 * (100000000:ℕ)^77 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^52) (h.1 i).2
        convert H using 1
        rw [show (77:ℕ)=25+52 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (77/25:ℝ)) (m := 77) (n := 52) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay431_directCoeff j) (localReplay431_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay431_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay431_tree.sound_of_rows hCore ranges localReplay431_tree_checked

theorem exclude300Mixed397Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (397:Fin 409)).1 (representativePattern (397:Fin 409)).2) : False := by
  rw [show representativePattern (397:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(307/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(77/25 : ℝ))≤(((10499835488609/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(77/25 : ℝ)=(18525/417263 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10499835488609/10000000000000:ℚ)) (p:=(18525/417263:ℚ)) ⟨3, 2, 1⟩ ⟨10499835488609, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed397Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(77/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase397
end


section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay432_anchorFacts :
    (14009/12500 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    scalarEnvelope (77/25 : ℝ) (405153/500000 : ℝ)<cyclicRatio (77/25 : ℝ) (85317/100000 : ℝ) ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/(77/25 : ℝ))≤1 := by
  let v0 : ℝ := (77/25 : ℝ)
  have h0 : (⟨(77/25:ℚ), (77/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (77/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (85317/100000 : ℝ)
  have h8 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v10 : ℝ := (14683/100000 : ℝ)
  have h10 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v12 : ℝ := (114683/100000 : ℝ)
  have h12 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (405153/500000 : ℝ)
  have h16 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6131822489527/10000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6131822489527,6131822489530)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(27151234473/10000000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (27151234473,27151234476)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(84561443244909/10000000000000:ℚ), (5285090202807/625000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,84561443244912)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2615827449661/5000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5231654899322,5231654899325)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26131822489527/10000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(27151234473/5000000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16923149142771/2000000000000:ℚ), (10576968214233/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7615827449661/5000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7615827449661/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13659811541129/10000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26131822489527/10000000000000:ℚ) (13659811541129,13659811541132)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13659811541129,13659811541132)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20004169004093/10000000000000:ℚ), (312565140689/156250000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16923149142771/2000000000000:ℚ) (20004169004093,20004169004096)) (right:=powerIntervalFromScaled (10576968214233/1250000000000:ℚ) (20004169004093,20004169004096)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4576847731527/5000000000000:ℚ), (9153695463057/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7615827449661/10000000000000:ℚ) (9153695463054,9153695463057)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9153695463057)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(2928908490993/2000000000000:ℚ), (14644542454971/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14285962253249/10000000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14285962253249,14285962253252)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16383570090893/10000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5461190030297/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(999499519787/2500000000000:ℚ), (3997998079151/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5355457545029/10000000000000:ℚ), (1071091509007/2000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(846304536943/10000000000000:ℚ), (423152268473/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6002001920849/10000000000000:ℚ), (1500500480213/2500000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(11207262629527/10000000000000:ℚ), (5603631314773/5000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(846304536943/5000000000000:ℚ), (423152268473/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(2801798757403/2500000000000:ℚ), (11207195029653/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (11207262629527/10000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11207195029653/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3571490563313/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(85317/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using ((by norm_num : (14009/12500 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11207195029653/10000000000000 : ℝ)<(11207262629527/10000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay432_rateCell0 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (85317/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (85317/100000 : ℝ) := by
  have hpI : (⟨(77/25:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (85317/100000 : ℝ)
  have h6 : (⟨(85317/100000:ℚ), (85317/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (85317/100000:ℚ)
  let v8 : ℝ := (14683/100000 : ℝ)
  have h8 : (⟨(14683/100000:ℚ), (14683/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (14683/100000:ℚ)
  let v10 : ℝ := (114683/100000 : ℝ)
  have h10 : (⟨(114683/100000:ℚ), (114683/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (114683/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/309:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (405153/500000 : ℝ)
  have h14 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (405153/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/77 : ℝ)
  have h18 : (⟨(25/77:ℚ), (25/77:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/77:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23793:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(405153/500000:ℚ), (405153/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(612209309981/1000000000000:ℚ), (613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) (right:=powerIntervalFromScaled (85317/100000:ℚ) (6122093099810,6131822489530)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(3329413539/1250000000000:ℚ), (6787808619/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) (right:=powerIntervalFromScaled (14683/100000:ℚ) (26635308312,27151234476)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(84561443244909/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (84561443244909,85149614596270)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5220662027899/10000000000000:ℚ), (209266195973/400000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (5220662027899,5231654899325)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(2612209309981/1000000000000:ℚ), (2613182248953/1000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(3329413539/625000000000:ℚ), (6787808619/1250000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(84614713861533/10000000000000:ℚ), (42601958532611/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15220662027899/10000000000000:ℚ), (609266195973/400000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7610331013949/10000000000000:ℚ), (7615827449663/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6822193619641/5000000000000:ℚ), (3414952885283/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2612209309981/1000000000000:ℚ) (13644387239282,13658160094673)) (right:=powerIntervalFromScaled (2613182248953/1000000000000:ℚ) (13646031681008,13659811541132)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19959253816973/10000000000000:ℚ), (20049209782529/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (84614713861533/10000000000000:ℚ) (19959253816973,20004089801768)) (right:=powerIntervalFromScaled (42601958532611/5000000000000:ℚ) (20004126812747,20049209782529)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1143943753319/1250000000000:ℚ), (4578157688647/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7610331013949/10000000000000:ℚ) (9151550026552,9154176271075)) (right:=powerIntervalFromScaled (7615827449663/10000000000000:ℚ) (9153695463054,9156315377294)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7305830595419/5000000000000:ℚ), (7347053931747/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(1783685106577/1250000000000:ℚ), (3571490563313/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14285962253252)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(3272933745241/2000000000000:ℚ), (16383570090897/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5454889575401/10000000000000:ℚ), (5461190030299/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3993385676643/10000000000000:ℚ), (4002517617337/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2652946068253/5000000000000:ℚ), (2694169404581/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(421842311353/5000000000000:ℚ), (106056246681/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-99247784217/625000000000:ℚ), (-1587964547471/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨85317, 50000, -1⟩ ⟨85317, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-973711672477/10000000000000:ℚ), (-972166679881/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1504384533977/5000000000000:ℚ), (-2994273374033/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-575905050269/5000000000000:ℚ), (-114583411671/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(2400490855483/2500000000000:ℚ), (1200710913903/1250000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨2612209309981, 2000000000000, 1⟩ ⟨2613182248953, 2000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-5378748705881/5000000000000:ℚ), (-5373898769321/5000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-19184798240073/10000000000000:ℚ), (-2398099780009/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨14683, 12500, -3⟩ ⟨14683, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-2604454777/500000000000:ℚ), (-25549650801/5000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-2604454777/250000000000:ℚ), (-25549650801/2500000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(14653381492321/2500000000000:ℚ), (7377651910397/1250000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(14627336944551/2500000000000:ℚ), (14729754169993/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(45052197789217/2500000000000:ℚ), (91029880770557/5000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10575147092059/5000000000000:ℚ), (21516324198537/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(5338807703021/2500000000000:ℚ), (5356155786821/2500000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨84614713861533, 80000000000000, 3⟩ ⟨42601958532611, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-137164481583/5000000000000:ℚ), (161093386453/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(228625474919/10000000000000:ℚ), (5958133701/250000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(18259793937/2000000000000:ℚ), (95390140419/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(12110562133/2500000000000:ℚ), (12849859891/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(5997482382663/10000000000000:ℚ), (6006614323357/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8763318057349/10000000000000:ℚ), (4413091938091/5000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(2618367143869/2500000000000:ℚ), (2183718159643/2000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4589116814527/5000000000000:ℚ), (1204618625673/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4613337938793/5000000000000:ℚ), (2422087111237/2500000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2815249136423/10000000000000:ℚ), (2903419512233/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15889326083797/5000000000000:ℚ), (1376552905333/400000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-105171662439/500000000000:ℚ), (-2103433248779/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨405153, 250000, -1⟩ ⟨405153, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1100443686139/10000000000000:ℚ), (-274532852253/2500000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(52/25:ℚ), (209/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1610706951417/2500000000000:ℚ), (6456394126817/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) (right:=powerIntervalFromScaled (405153/500000:ℚ) (6442827805668,6456394126817)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-340037099017/1000000000000:ℚ), (-845561184939/2500000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7610331013949/5000000000000:ℚ), (7615827449663/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-446809867263/2000000000000:ℚ), (-2220536614117/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2730784248327/10000000000000:ℚ), (-1361782260279/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7610331013949, 5000000000000, -1⟩ ⟨7615827449663, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(489515184243/10000000000000:ℚ), (51024763421/1000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(94847/500000:ℚ), (94847/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(108499633171/625000000000:ℚ), (1736898089181/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(3399181947/400000000000:ℚ), (88624814087/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(71180374259/10000000000000:ℚ), (14397347149/2000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(71180374259/5000000000000:ℚ), (14397347149/1000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(59024449293/100000000000:ℚ), (622536865039/1000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (405153/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7347053931747/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4578157688647/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15889326083797/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(622536865039/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(405153/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7347053931747/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4578157688647/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(85317/100000 : ℝ)|=(14683/100000 : ℝ) by norm_num, show |(2:ℝ)-(85317/100000 : ℝ)|=(114683/100000 : ℝ) by norm_num, show (1:ℝ)/(77/25 : ℝ)=(25/77 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (622536865039/1000000000000 : ℝ)≤(15889326083797/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary77d25To309d100 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
    1<affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p ∧ affineFrameK (77/25 : ℝ) (14009/12500 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (699987/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (77/25 : ℝ) (309/100 : ℝ),
      0<affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (85317/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (85317/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (77/25 : ℝ) (405153/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (85317/100000 : ℝ) := by
    intro x hx
    exact localReplay432_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay432_anchorFacts.1 localReplay432_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(77/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))).trans localReplay432_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay434_supportWords : Array ℕ := #[121080603315127364812884608524218657279189260784201134386732967682501719159767396093041790151523116998434596116387665197206414802849612110912083561888350182039911632209495109531641736861408478277618199209904348306864589252547092621493568229060394049323887845645949788499625615211626230343268104921888610172130684678911448922797298322877131746874557860708770289947801571189221472316494779081453380529028116237783522,
  800043007373173196204610926557571970147040074940742492327071789201825776739580680363630134001112054103460048520215587234150675083348975811125352671418148675176816624758440040728338824570490592123127809296521241347343417850723589028058786576136758616275154820831871913284561519702139451472236542240894458461712690733049580217147671456334020522827538351346970306885828687797591273638428286224223825092248271618913513,
  19514198866895896769379096805996634322678649816347470946066044888795382431730841807585210592482064794595]

private def localReplay434_model : ClippedChartReplay 64 36 10 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (309/209:ℚ) localReplay434_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10713584504463/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2430206376837/2500000000000:ℚ),(324366829731/2500000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay434_tree : ClippedChartTree 36 10 1 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3232652954980899914433967282331810654400807835103308995713205515021516354485502299023132473661037628076913137360268704110292502646551797184223241736669799736840452661669687019514153060237501242704707212563226459660229088416116764814844014368702720 (-58175994123119349303/15625000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3130934374374103670452083507157857042346503164462388247156452921229749112564506639529924233680696503375869690151642335926807567834738309340387417333195772549743512711622635552655007432100492665585268027538803498243574306052253261780652198843854976 (-90152685818981739/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3006261049894390941186951815109487314082380963935227674489918039348935761049491661929006992952384062445316817395884625329010865179415109078071396057681799567772135982582368980769214008707952124205783522425071489906046159381326346118671890129330306 (-432814102257314673/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3218429038318312339465902634484093154717128526541093265948287302937825281419070094426259635157995883752917744045863968971780342970431967840381663737360450153233634029340812263104786502595118276222649311051108309218706229198674036895274133099905281 (-926720229780794602461/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3063345608891098462771791067968613683730649551582720467048271109389215996714461534069024117443427972054691997075435177451644281381416702300716047051656324806631852230914034653903027614372379730734162667197257060703992243305353372235495748202885377 (-1764130466754322746969/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3215683926173407594071602101461121049412637471722099230463452983504757670857056483298770924617112570175954164956438993017408838639968627224500957406640026642532212352247657711466559949866236978244509035035972073798273074881767116388978904261722369 (-185185960573920433881/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3154360828174280404751173368956755758947641515696949253420357155098153396970954695361903905442679818279778411957978074589293436194383991725113098478357184306719564231007511563689963725264430379346874804257713954649168510295780819913504026697654400 (-18165446709724921317/5000000000000000000:ℚ) true))

private theorem localReplay434_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay434_model.capPower j) (localReplay434_model.caps j) (77/25:ℚ) := by
  decide +kernel

private def localReplay434_directCaps : Array ℕ := #[672650726793503917462075, 496855996622079038196232, 569185677113013753632806, 635572860976853084103561, 645226705017760564926431, 447445795604810516970465, 610247014501632112409421, 723972325060361272595051, 331025353711148902933422, 1051353968185353862531112, 180626367753549140317931, 926731384970937341718512, 754722650499782638987315, 600479858713197666934864, 241985138727429361851519, 1302211331750235130490014, 772787921182710879130617, 349262861217229793175211, 600479858713197666934864, 786797179200511644784508, 524015963147325098174292, 504906884737206716239736, 477292212366884031198096, 583095836657892721275800, 532064468294384214001647, 1157088145991555908818656, 53319161909139882200180, 857772809079608219236349, 472757068666340367284355, 377302427075458872861757, 924241923150626436040344, 307086543909256686329049, 84706603862095483562239, 1210131307416736907966808, 84300840552785493803188, 574713105169252138825477]

private def localReplay434_directCoeff (j : Fin 36) (i : Fin 3) : ℤ :=
  let code := localReplay434_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay434_directUpper (j : Fin 36) (i : Fin 3) : ℕ :=
  (localReplay434_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay434_directValid (j : Fin 36) : Prop :=
  (∀ i : Fin 3, (localReplay434_directCoeff j i).natAbs≤100000000 ∧
    (localReplay434_directCoeff j i).natAbs^309≤(100000000:ℕ)^100*(localReplay434_directUpper j i)^209) ∧
  localReplay434_directUpper j 0 + localReplay434_directUpper j 1 + localReplay434_directUpper j 2≤100000000

private theorem localReplay434_support_checked : ∀ j, localReplay434_directValid j := by
  decide +kernel

private theorem localReplay434_tree_checked : localReplay434_tree.check localReplay434_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed397Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay434_model.core.parameters p X localReplay434_model.core.orders localReplay434_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay434_model.core.signs i (localReplay434_model.core.orders i 0))
    (bank : ∀ j,(localReplay434_model.bank j).eval (chartPoint p X)≤(localReplay434_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay434_model.core.orders localReplay434_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay434_model p (77/25:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay434_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay434_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay434_support_checked j
      have power (i : Fin 3) :
          (localReplay434_directCoeff j i).natAbs^309 * (100000000:ℕ)^209 ≤
            (localReplay434_directUpper j i)^209 * (100000000:ℕ)^309 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^209) (h.1 i).2
        convert H using 1
        rw [show (309:ℕ)=100+209 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (309/100:ℝ)) (m := 309) (n := 209) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay434_directCoeff j) (localReplay434_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay434_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay434_tree.sound_of_rows hCore ranges localReplay434_tree_checked

theorem exclude300Mixed397Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (397:Fin 409)).1 (representativePattern (397:Fin 409)).2) : False := by
  rw [show representativePattern (397:Fin 409)=(localReplay434_model.core.orders,localReplay434_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay434_model.core.parameters.k:ℝ) (localReplay434_model.core.parameters.A:ℝ)
      (localReplay434_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay434_model.core.orders localReplay434_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay434_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay434_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay434_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay434_model.core.parameters.firstTail:ℝ)+(localReplay434_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay434_model.core.signs i (localReplay434_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed397Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase397
end


section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay435_anchorFacts :
    (5621/5000 : ℝ)<cyclicRatio (309/100 : ℝ) (21267/25000 : ℝ) ∧
    scalarEnvelope (309/100 : ℝ) (100831/125000 : ℝ)<cyclicRatio (309/100 : ℝ) (21267/25000 : ℝ) ∧
    (175199/250000 : ℝ)*(3:ℝ)^(1/(309/100 : ℝ))≤1 := by
  let v0 : ℝ := (309/100 : ℝ)
  have h0 : (⟨(309/100:ℚ), (309/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (309/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21267/25000 : ℝ)
  have h8 : (⟨(21267/25000:ℚ), (21267/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21267/25000:ℚ)
  let v10 : ℝ := (3733/25000 : ℝ)
  have h10 : (⟨(3733/25000:ℚ), (3733/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3733/25000:ℚ)
  let v12 : ℝ := (28733/25000 : ℝ)
  have h12 : (⟨(28733/25000:ℚ), (28733/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28733/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (100831/125000 : ℝ)
  have h16 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100831/125000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(24268202969/40000000000:ℚ), (6067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21267/25000:ℚ) (6067050742250,6067050742253)) (right:=powerIntervalFromScaled (21267/25000:ℚ) (6067050742250,6067050742253)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(28055923071/10000000000000:ℚ), (14027961537/5000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3733/25000:ℚ) (28055923071,28055923074)) (right:=powerIntervalFromScaled (3733/25000:ℚ) (28055923071,28055923074)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(85149614596267/10000000000000:ℚ), (8514961459627/1000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85149614596270)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2574090157053/5000000000000:ℚ), (5148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (5148180314106,5148180314109)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (5148180314106,5148180314109)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(104268202969/40000000000:ℚ), (26067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(28055923071/5000000000000:ℚ), (14027961537/2500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(85205726442409/10000000000000:ℚ), (42602863221209/5000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7574090157053/5000000000000:ℚ), (15148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7574090157053/10000000000000:ℚ), (1514818031411/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(3408769070443/2500000000000:ℚ), (545403051271/400000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (104268202969/40000000000:ℚ) (13635076281772,13635076281775)) (right:=powerIntervalFromScaled (26067050742253/10000000000000:ℚ) (13635076281772,13635076281775)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(20004264288957/10000000000000:ℚ), (20004264288961/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (85205726442409/10000000000000:ℚ) (20004264288957,20004264288960)) (right:=powerIntervalFromScaled (42602863221209/5000000000000:ℚ) (20004264288958,20004264288961)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4570022903549/5000000000000:ℚ), (4570022903551/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7574090157053/10000000000000:ℚ) (9140045807098,9140045807101)) (right:=powerIntervalFromScaled (1514818031411/2000000000000:ℚ) (9140045807099,9140045807102)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14671178859259/10000000000000:ℚ), (7335589429633/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(1783685106577/1250000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14269480852616,14269480852619)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(2050024966691/1250000000000:ℚ), (16400199733533/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(5466733244509/10000000000000:ℚ), (5466733244511/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(4009316216159/10000000000000:ℚ), (2004658108081/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2664410570367/5000000000000:ℚ), (5328821140741/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(429977096449/5000000000000:ℚ), (429977096451/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(2995341891919/5000000000000:ℚ), (5990683783841/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(702627704329/625000000000:ℚ), (2248408653857/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(24169/125000:ℚ), (24169/125000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(429977096449/2500000000000:ℚ), (429977096451/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11241994143171/10000000000000:ℚ), (1405249267903/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (702627704329/625000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(1405249267903/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14269480852619/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21267/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num] using ((by norm_num : (5621/5000 : ℝ)<(702627704329/625000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (1405249267903/1250000000000 : ℝ)<(702627704329/625000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(175199/250000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay435_rateCell0 (p : ℝ) (ha : (309/100 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21267/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21267/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21267/25000 : ℝ) := by
  have hpI : (⟨(309/100:ℚ), (31/10:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21267/25000 : ℝ)
  have h6 : (⟨(21267/25000:ℚ), (21267/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21267/25000:ℚ)
  let v8 : ℝ := (3733/25000 : ℝ)
  have h8 : (⟨(3733/25000:ℚ), (3733/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3733/25000:ℚ)
  let v10 : ℝ := (28733/25000 : ℝ)
  have h10 : (⟨(28733/25000:ℚ), (28733/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28733/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(10/31:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (100831/125000 : ℝ)
  have h14 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100831/125000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/309 : ℝ)
  have h18 : (⟨(100/309:ℚ), (100/309:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/309:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (10/9579:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(100831/125000:ℚ), (100831/125000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(378577942667/625000000000:ℚ), (6067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21267/25000:ℚ) (6057247082672,6067050742253)) (right:=powerIntervalFromScaled (21267/25000:ℚ) (6057247082672,6067050742253)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(27527434749/10000000000000:ℚ), (14027961537/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3733/25000:ℚ) (27527434749,28055923074)) (right:=powerIntervalFromScaled (3733/25000:ℚ) (27527434749,28055923074)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(85149614596267/10000000000000:ℚ), (17148375400581/2000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (85149614596267,85741877002905)) (right:=powerIntervalFromScaled (2:ℚ) (85149614596267,85741877002905)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(642141300417/1250000000000:ℚ), (5148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (5137130403336,5148180314109)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (5137130403336,5148180314109)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(1628577942667/625000000000:ℚ), (26067050742253/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(27527434749/5000000000000:ℚ), (14027961537/2500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(17040933893153/2000000000000:ℚ), (85797988849053/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(1892141300417/1250000000000:ℚ), (15148180314109/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(1892141300417/2500000000000:ℚ), (1514818031411/2000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13619792588799/10000000000000:ℚ), (545403051271/400000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1628577942667/625000000000:ℚ) (13619792588799,13633416501252)) (right:=powerIntervalFromScaled (26067050742253/10000000000000:ℚ) (13621445361593,13635076281775)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(2494936494059/1250000000000:ℚ), (2004915860217/1000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (17040933893153/2000000000000:ℚ) (19959491952472,20004183980271)) (right:=powerIntervalFromScaled (85797988849053/10000000000000:ℚ) (20004221177663,20049158602170)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1142235948603/1250000000000:ℚ), (4571348692821/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1892141300417/2500000000000:ℚ) (9137887588824,9140545504450)) (right:=powerIntervalFromScaled (1514818031411/2000000000000:ℚ) (9140045807099,9142697385642)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7319171356287/5000000000000:ℚ), (7360302468431/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14253124614263/10000000000000:ℚ), (14269480852619/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14253124614263,14269480852619)) (right:=powerIntervalFromScaled (3:ℚ) (14253124614263,14269480852619)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(511918786927/312500000000:ℚ), (16400199733533/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2730233530277/5000000000000:ℚ), (5466733244511/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(31286879537/78125000000:ℚ), (802763068361/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2639697531569/5000000000000:ℚ), (2680828643713/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(428651307179/5000000000000:ℚ), (107764051397/1250000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1617192493273/10000000000000:ℚ), (-202149061659/1250000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21267, 12500, -1⟩ ⟨21267, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-245289722917/2500000000000:ℚ), (-979573451199/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-3041592564171/10000000000000:ℚ), (-756720491051/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-569957607/4882812500:ℚ), (-232238161051/2000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9577108354661/10000000000000:ℚ), (9580870001381/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨1628577942667, 1250000000000, 1⟩ ⟨26067050742253, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10748143180517/10000000000000:ℚ), (-2684574789979/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-9508318124679/5000000000000:ℚ), (-19016636249357/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3733, 3125, -3⟩ ⟨3733, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-26676464187/5000000000000:ℚ), (-52347921349/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-26676464187/2500000000000:ℚ), (-52347921349/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(14755303820791/2500000000000:ℚ), (29715870150243/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(3682156839151/625000000000:ℚ), (14831761114447/2500000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(1456366673021/80000000000:ℚ), (183913837819143/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(5304490133443/2500000000000:ℚ), (4316989643227/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(5356177863189/2500000000000:ℚ), (171952837859/80000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨17040933893153, 16000000000000, 3⟩ ⟨85797988849053, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-276144198603/10000000000000:ℚ), (160236763379/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(59494926541/2500000000000:ℚ), (123911863383/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(95304222707/10000000000000:ℚ), (12433983457/1250000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(10062972857/2000000000000:ℚ), (13333351603/2500000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1197236931639/2000000000000:ℚ), (46838120463/78125000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8762782256741/10000000000000:ℚ), (8825413981709/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10462154961313/10000000000000:ℚ), (1363547492987/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4583879293113/5000000000000:ℚ), (4813548443733/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9218073450511/10000000000000:ℚ), (4840215146939/5000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(696800305817/2500000000000:ℚ), (2874736886781/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(16032899380981/5000000000000:ℚ), (34731723755947/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-268584861579/1250000000000:ℚ), (-2148678892631/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨100831, 62500, -1⟩ ⟨100831, 62500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-1106178637639/10000000000000:ℚ), (-551902183317/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3429153776681/10000000000000:ℚ), (-3410755492899/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(209/100:ℚ), (21/10:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6368490845247/10000000000000:ℚ), (6382189398733/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (100831/125000:ℚ) (6368490845247,6382189398733)) (right:=powerIntervalFromScaled (100831/125000:ℚ) (6368490845247,6382189398733)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3429153776681/10000000000000:ℚ), (-3410755492899/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(1892141300417/1250000000000:ℚ), (1514818031411/1000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-1132696120503/5000000000000:ℚ), (-45031883991/200000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-891461059/3200000000:ℚ), (-694629650231/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨1892141300417, 1250000000000, -1⟩ ⟨1514818031411, 1000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(256563179959/5000000000000:ℚ), (21368864393/400000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(24169/125000:ℚ), (24169/125000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(883414420537/5000000000000:ℚ), (1767758824909/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(90660645181/10000000000000:ℚ), (94437496523/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(90660645181/10000000000000:ℚ), (94437496523/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(36748388629/5000000000000:ℚ), (74323780951/10000000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(36748388629/2500000000000:ℚ), (74323780951/5000000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1219806689339/2000000000000:ℚ), (6424601189757/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (100831/125000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7360302468431/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4571348692821/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (16032899380981/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(6424601189757/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(100831/125000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7360302468431/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4571348692821/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(16032899380981/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21267/25000 : ℝ)|=(3733/25000 : ℝ) by norm_num, show |(2:ℝ)-(21267/25000 : ℝ)|=(28733/25000 : ℝ) by norm_num, show (1:ℝ)/(309/100 : ℝ)=(100/309 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (6424601189757/10000000000000 : ℝ)≤(16032899380981/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary309d100To31d10 (p : ℝ) (ha : (309/100 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
    1<affineFrameK (309/100 : ℝ) (5621/5000 : ℝ) (0 : ℝ) p ∧ affineFrameK (309/100 : ℝ) (5621/5000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (175199/250000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (309/100 : ℝ) (31/10 : ℝ),
      0<affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21267/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21267/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (309/100 : ℝ) (100831/125000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21267/25000 : ℝ) := by
    intro x hx
    exact localReplay435_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay435_anchorFacts.1 localReplay435_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(309/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(175199/250000 : ℝ))).trans localReplay435_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP31D10N64 : supportGrid310SharedP31D10N64.Valid (31/21:ℚ) (31/21:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase379

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase379

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase383

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase383

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase397

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay437_supportWords : Array ℕ := #[833570156646631478869204123117011372763310683676428803576627444026591322270573240572115689890715433868101286794360405926475194297588938948199279457295921554492726503070191142558581605728080329552798196719078417642351409189979935002624450564158825088513701014859584485475267734546241783430378037431180452632694468337331392109730302497598443281864222612382057230740503111741605396874665657819909525528370916794518051,
  322483380045472712977983009386197852434027748508889371758225285934464922606236077424303360850730767087493084214951594680358031638259177145980586217080898296112349978091862532133997398648275645366941937717165769304142892639066117859789896106256799204496048035057726960496331993802918455854014861943917491256793150706894983279593422325892773158960758989757149525369776236732412718378968785291493209387910042345858502,
  116498986734534624763589217784817503334253401808996802570907651374072851770595295569255516344898140060249580256211276845848952975948338145805127588324845853]

private def localReplay437_model : ClippedChartReplay 64 38 15 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay437_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(535330647669/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(233247023347/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(255167721661/625000000000:ℚ),(-1334728819909/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9722967182619/10000000000000:ℚ),(40182659451/312500000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(255167721661/625000000000:ℚ),(30430522519/100000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay437_tree : ClippedChartTree 38 15 1 :=
  .split 0 false
  (.split 2 false
  (.split 1 true
  (.split 2 false
  (.split 1 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3250971553443903596950638829693562926357417155850751221376429932696310911255391167452712737999890999153949443539689343258468746065933321180257725026807339162997665873110558557502786968728564938665082092671965409497630794166690446768192225649193088 (-1872181290322883268393/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3156623160446087099116340067547054365380432619110286884381355368784476696779977943273431656819494645474256264725789435043662927599036506336362511844453394299882218673420289863722838822748933847675458651252664187227736682319439715112910725671452800 (-22723093601456313/6250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3031328304089822007550330879742533969252599315237107104442115856860098640082269965543052356598391164690758171785861271371123663000625087506008240116396628646402530290470180045181322184744624900937741695752801103795672596969295734800136614321590402 (-87284613789051159/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3076240298551582334911172168317935130608027823951642131044504294850253235086325487113330031088282712748664952002951188700058246092777752900502586891539263890979533878449782600742135750952705398806154723807876014757039041550618754480991471747596549 (-276805684647483/78125000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3243776140744473135971564752717892538894878755776886737901116192698860101473420372964632701458511619797177315144413526945563403180914722549926261745541145629166944770684558084423968371658375004670858573063371919148628729183934091869059379076739333 (-934018723994220322581/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3043637562920644130535769630366354502750715583748879853920386731395132066215099006297611695310821071136867411566273532948165925653684370691604040603083700653164635827597040506975122666949025772268184240966682639043083412364922956563472243160768642 (-175278092077362201/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3232597709439446644547360746005603101726455215325746236341855128631584955733565353408587452744276345077391352123601152921671153194646445317460655334315428236886774845501625600150427810114795215096873765770146719220956815768691530239810401576026373 (-465400000031022753657/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3168664604728474526553194735970994184972196711773995414326802305166931368210868294742407356603326431820747851073410658769095100707955653986889069413497483954043164075860164314857408316780953321084352213747326404007062397557055386865742204768919680 (-182478197713439901/50000000000000000:ℚ) true))

private theorem localReplay437_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay437_model.capPower j) (localReplay437_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def localReplay437_directCaps : Array ℕ := #[436692334197887213748681, 640732959358387852783709, 696376644307530004923091, 505395451735908938091659, 558230941241124702976342, 617347153585121169731228, 486642751422745486313249, 325604587093240868752445, 1218109129482727451222233, 167953184998021347142416, 1107840617609076582905493, 780628256356330661699296, 600479858713197666934864, 238625633579597605553661, 1215780442661129231934573, 393431967676647707041971, 852554271471691852812407, 281473373577638244160943, 83591475818071064368546, 747425125349519259999644, 387111471379487603234355, 602409379544395387854849, 745832220975812452319533, 457704837393246219735072, 440069624106629744761389, 334268390517429802796420, 813240802915489659446029, 509745617286524437420394, 160094068622295488699929, 963760252725435973461719, 417936503478909635587361, 600479858713197666934864, 474698048050725496309880, 1295713232044638727252046, 107187420028962513908927, 319539231151309956161832, 84516851208611898208729, 568392429240659609331538]

private def localReplay437_directCoeff (j : Fin 38) (i : Fin 3) : ℤ :=
  let code := localReplay437_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay437_directUpper (j : Fin 38) (i : Fin 3) : ℕ :=
  (localReplay437_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay437_directValid (j : Fin 38) : Prop :=
  (∀ i : Fin 3, (localReplay437_directCoeff j i).natAbs≤100000000 ∧
    (localReplay437_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay437_directUpper j i)^21) ∧
  localReplay437_directUpper j 0 + localReplay437_directUpper j 1 + localReplay437_directUpper j 2≤100000000

private theorem localReplay437_support_checked : ∀ j, localReplay437_directValid j := by
  decide +kernel

private theorem localReplay437_tree_checked : localReplay437_tree.check localReplay437_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed397Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay437_model.core.parameters p X localReplay437_model.core.orders localReplay437_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay437_model.core.signs i (localReplay437_model.core.orders i 0))
    (bank : ∀ j,(localReplay437_model.bank j).eval (chartPoint p X)≤(localReplay437_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay437_model.core.orders localReplay437_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay437_model p (309/100:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay437_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay437_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay437_support_checked j
      have power (i : Fin 3) :
          (localReplay437_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay437_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay437_directCoeff j) (localReplay437_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay437_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay437_tree.sound_of_rows hCore ranges localReplay437_tree_checked

theorem exclude300Mixed397Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (397:Fin 409)).1 (representativePattern (397:Fin 409)).2) : False := by
  rw [show representativePattern (397:Fin 409)=(localReplay437_model.core.orders,localReplay437_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay437_model.core.parameters.k:ℝ) (localReplay437_model.core.parameters.A:ℝ)
      (localReplay437_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay437_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay437_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay437_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)+(localReplay437_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay437_model.core.signs i (localReplay437_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed397Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal.ProjectionCase397
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay438_supportWords : Array ℕ := #[308374477877440163097250118915093866705755970414060558529807245999852126391187569610614004321982742181624222954940892175232753988212415787395032984594014727958374086287812894780337185977015050273936509086210691949812695940507882978872889824070937226472473458949854270079880273328695124694555584246318701555592799518180919668339714289545740676100518953639240803044987000047505666408893673605513277225875128273993845,
  509435344423379434814429317611160992720619710139144658526599896803013684431602185064026667386146711465502625517591054059293799805409247101931857244985161075643891307346740109250716667486095430699829785841406749157751119551236503850941863708592332689483004360592714392702996445595325764581573424319981483976324947507591659838572281813722380588399940906232923872554528661180888087369772029446501850486630849432003314,
  4133535202155861093966480395128189029345643087396498995388797557594840951634619032676577938702007370885386541007688471793993742917747545156671587443145141611086905388494765763565759490076907567035584576043810797197103463928293443746596759768472045959370961139]

private def localReplay438_model : ClippedChartReplay 64 42 12 1 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (77/52:ℚ) localReplay438_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2429667610231/2500000000000:ℚ),(163649681977/1250000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10720632010019/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay438_tree : ClippedChartTree 42 12 1 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3214073835110249324106048308581945074092208922707099156700199030638239876699915692640062673966090194276010869026953475439526093569435703417226736906536234196788553448298842255080526526125292382676074359366316831241219275951525928936923607202889858 (-925466215409191318539/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3186636205971654648250426748991578654127833840456923673224387177655137587883022969071917720985921893258579921070041908811338391347966997410419540882521427177739042904910574319517913196015973965589950955415475735329944826455150141383250411156127874 (-917565768768961964139/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3200746740341952628959665394803506034599603670705409085521474146189679819167747731632161934479440500010873339898848112252244986205937993637836627143050190098333969098535303748500907965685019405791902354797461751177402893032406597294810827762122880 (-4608143755864134381/1250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3067043335457307704085247756354385593327892978127594276298484544848319147143006330369681586365549837659919474808161516539175176589788857619284971411260644243555815867048207190100652205799787844105617908633890573028433605665106278581771126378930306 (-441564981820187580597/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3081511207679185524490513784719256491475755866762457915993908279932453679725619787292592447614983507907189427463931970524433787512920271562534985024601286448847052272886585156130878958085925867307669476261189329372925474859839646616768245082652938 (-1774591732246478446779/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3168259106100775062348020091241512952697552697171355406276815642965762102115603012615983864366365988848554719513328322289712704126146781507192778458700236465631655196141690991657666030518182848028024934722521253532792842104822381069754869736935554 (-7298193770375433/2000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3213678885489757979815759806033929647799036305879134451253335410505291593402890222280240074058414747900429181076387488008673807755778247796953294285630114023380485432733613837621612143327541679627619481714203935951805053179923963502420035676823682 (-74028198440785107/20000000000000000:ℚ) true))

private theorem localReplay438_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay438_model.capPower j) (localReplay438_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay438_directCaps : Array ℕ := #[600479858713197666934864, 497156907206693982108547, 755373367813750311628318, 562985014148206371657678, 584824805299735420654459, 512500779385139561602322, 524359873649709712302864, 765125175291486365136074, 586155764400133071073294, 522464469227089076879605, 418435516677212497117655, 767363913947973858719744, 740992833965742278724134, 360365671033200429330882, 730235226864126320196714, 641763508437293485976342, 455197698326492789303813, 908868833150746784130228, 462483873727700923370315, 409559622827542890757952, 577722355335115323827537, 581182781043938425206079, 1011373698106806380306934, 370983340871814442419921, 1491269723058654111478291, 279091837789643652285066, 915630155348309643507036, 382500143354083769837020, 765125175291486365136074, 316531471295659622976199, 360515060480349523639171, 131565768700049540416532, 419538030527659361427243, 969951480584557595802995, 504150349606757675028139, 1255798730098938831333374, 62030406436975749033529, 384428384878810271642742, 1090321091843289817120604, 1208942631057614670009066, 77950668065346215032607, 540134955909097642534946]

private def localReplay438_directCoeff (j : Fin 42) (i : Fin 3) : ℤ :=
  let code := localReplay438_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay438_directUpper (j : Fin 42) (i : Fin 3) : ℕ :=
  (localReplay438_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay438_directValid (j : Fin 42) : Prop :=
  (∀ i : Fin 3, (localReplay438_directCoeff j i).natAbs≤100000000 ∧
    (localReplay438_directCoeff j i).natAbs^77≤(100000000:ℕ)^25*(localReplay438_directUpper j i)^52) ∧
  localReplay438_directUpper j 0 + localReplay438_directUpper j 1 + localReplay438_directUpper j 2≤100000000

private theorem localReplay438_support_checked : ∀ j, localReplay438_directValid j := by
  decide +kernel

private theorem localReplay438_tree_checked : localReplay438_tree.check localReplay438_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed399Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay438_model.core.parameters p X localReplay438_model.core.orders localReplay438_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay438_model.core.signs i (localReplay438_model.core.orders i 0))
    (bank : ∀ j,(localReplay438_model.bank j).eval (chartPoint p X)≤(localReplay438_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay438_model.core.orders localReplay438_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay438_model p (307/100:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay438_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay438_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay438_support_checked j
      have power (i : Fin 3) :
          (localReplay438_directCoeff j i).natAbs^77 * (100000000:ℕ)^52 ≤
            (localReplay438_directUpper j i)^52 * (100000000:ℕ)^77 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^52) (h.1 i).2
        convert H using 1
        rw [show (77:ℕ)=25+52 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (77/25:ℝ)) (m := 77) (n := 52) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay438_directCoeff j) (localReplay438_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay438_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay438_tree.sound_of_rows hCore ranges localReplay438_tree_checked

theorem exclude300Mixed399Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (399:Fin 409)).1 (representativePattern (399:Fin 409)).2) : False := by
  rw [show representativePattern (399:Fin 409)=(localReplay438_model.core.orders,localReplay438_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay438_model.core.parameters.k:ℝ) (localReplay438_model.core.parameters.A:ℝ)
      (localReplay438_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay438_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay438_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay438_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)+(localReplay438_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)+(((884780311333/5000000000000:ℚ):ℚ):ℝ)=(14302570247237/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (307/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12533009624571/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(307/100:ℚ)) ⟨12533009624571, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14302570247237/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(307/100:ℚ)) ⟨14302570247237, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(307/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(77/25 : ℝ))≤(((10499835488609/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(77/25 : ℝ)=(18525/417263 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10499835488609/10000000000000:ℚ)) (p:=(18525/417263:ℚ)) ⟨3, 2, 1⟩ ⟨10499835488609, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay438_model.core.signs i (localReplay438_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed399Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(77/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10499835488609/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay439_supportWords : Array ℕ := #[276156231815916808835888097064829486127867461368533933285092791768702191471939519097207647617696158387586162361862465908172501215978781899781684278126613320676873717546819330690090193530106168313280630403061440585385530370557891096047722541092785098895103939985552246830059967089685057016394905792374652996629445387146774510778294583204993104036546888075305322727754770416008643886483187321020477807649519626528269,
  330340019547488679365848056351089306095753540371682435194006478567706054228280325990970354801659133819467274053659147233489369685215303834087281676512841212423895425264513550821929872913609581235444518780703289881595283583164541361386825029702191496813624086495172149319797798183032934010916322319794760164182340940880125994407447935162912543304977753625406742263668469092371504335739136110052930674161653946984032,
  178747355222314843288548737535375870780711201709580333832118911730789620452121136793902628993020559560281353902441250993396136598427215854579520781463283660971969176164737559776598579771890145632550639096237655902127736765711805240447892327519825304923469504317256445440319551966322867026810314984963388250447728549540519101746412860023004118364051757243216569900067748276723437361484715322630263052953090258538511,
  1927573019212549714979214943900932667058592791236668]

private def localReplay439_model : ClippedChartReplay 64 50 11 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (309/209:ℚ) localReplay439_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2430206376837/2500000000000:ℚ),(324366829731/2500000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2430206376837/2500000000000:ℚ),(324366829731/2500000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(321520889263/2500000000000:ℚ),(302097926173/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10713584504463/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay439_tree : ClippedChartTree 50 11 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3232133448934557113706317494297957672312979448219982035119891180464278587660494049778724071406887949544895499310239313310040707010932256721673662047382847342318809350656052586485205486166269518562107254943504501103942719487984273406713146011861122 (-930666299423703206703/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3203117453895223526805512014098332376574915075851764760423749788437605462672147252592478892061130793084515271521342841269390749936637431884838574307828588611118432856020956787825890555983550380696999203483133964695227773965255732178093366982226050 (-368924553597968402769/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3216109767454513832414251403060087938875710734093067774736633074948725609206317718251146396635133022932151837718985212875871861230967358353299798055481779348130455810915511516261637758137051668096966810849406593913672137697183893116150940558749824 (-231513106961998929/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3179209730943966324939325072028556966280996862700670239593172439891467401903612994321930489138092344401515413173448099705399429256769475503812363312615958470030251627278066221673996196142804351123536045816978902746092005293501755068811971357548672 (-915427370248881399/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3109488138531970850090617682230190275706867599233367606920275558599244036121952443981341695500433010900298419612978777989116931572951426022597424813671676273863169151281150047436973962465841816787052334289556020653898336450433669118184071706398848 (-447675802011164493/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3084523691574690474005554826593434564477567838252451669288741129774710227838067700327761657135575990447693477860307026834377924430573333748118964310236708426493131742583121532944447511398006322315756004923763331383219205839302948471293910833893506 (-22204082339818602747/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3186207108824126838545809417106858860111029464302764770153815452393299933746078947217070027083471578895997457572947480254070937800286715689859219628550830593292073836876232623631267925258181851422417727339973360393131713122736554586579904258715778 (-917442196785942633/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3231072609513376585786905066783756750022446767218866651206759386147029010626086824186664328070011160283012592458887581253875693911570198038153028328694249789828569343452808101822978413601897416674236408593515328620635170286836591795183233247744130 (-930360845505249267/250000000000000000:ℚ) true))

private theorem localReplay439_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay439_model.capPower j) (localReplay439_model.caps j) (77/25:ℚ) := by
  decide +kernel

private def localReplay439_directCaps : Array ℕ := #[600479858713197666934864, 479110425208456276780525, 637126512506681016367534, 616308172898373472684756, 567181539354399334083936, 514578956053295979968838, 734987247786482207343331, 548755008559080210830785, 768038643984131919234374, 594599257055430113753785, 582887752389237590482014, 408444550676006242152035, 528546294513935395154514, 524216118046846738392875, 711273598273130285816823, 745329674378993275655315, 892705918461532376430342, 495160155172876195142876, 460114890501406262192617, 833350636974074873323600, 445605949407733378864391, 416307816490824327077535, 364117025389807189641854, 678787978261925364162597, 964921373173879772965814, 416347090624072769704628, 486504669321456672953880, 1504223102378706406114483, 1335294306604678941591239, 1007966237373428519073035, 607308592017479820105086, 575761379972816136493241, 906561166637039979450036, 982565018032817456125057, 601766483064174673771772, 301047500415608972943954, 768038643984131919234374, 321113397506745211636872, 358186969683910974113732, 97226234919674996059542, 148041953645324486601294, 501628730459350565437452, 1247102945811749222671434, 436902203725103857185313, 42246202338165294138734, 1078770101624694764063095, 451333572633858359246298, 1083572501973272730574268, 1312032709807826808679249, 93953362256534758623690]

private def localReplay439_directCoeff (j : Fin 50) (i : Fin 3) : ℤ :=
  let code := localReplay439_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay439_directUpper (j : Fin 50) (i : Fin 3) : ℕ :=
  (localReplay439_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay439_directValid (j : Fin 50) : Prop :=
  (∀ i : Fin 3, (localReplay439_directCoeff j i).natAbs≤100000000 ∧
    (localReplay439_directCoeff j i).natAbs^309≤(100000000:ℕ)^100*(localReplay439_directUpper j i)^209) ∧
  localReplay439_directUpper j 0 + localReplay439_directUpper j 1 + localReplay439_directUpper j 2≤100000000

private theorem localReplay439_support_checked : ∀ j, localReplay439_directValid j := by
  decide +kernel

private theorem localReplay439_tree_checked : localReplay439_tree.check localReplay439_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed399Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay439_model.core.parameters p X localReplay439_model.core.orders localReplay439_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay439_model.core.signs i (localReplay439_model.core.orders i 0))
    (bank : ∀ j,(localReplay439_model.bank j).eval (chartPoint p X)≤(localReplay439_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay439_model.core.orders localReplay439_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay439_model p (77/25:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay439_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay439_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay439_support_checked j
      have power (i : Fin 3) :
          (localReplay439_directCoeff j i).natAbs^309 * (100000000:ℕ)^209 ≤
            (localReplay439_directUpper j i)^209 * (100000000:ℕ)^309 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^209) (h.1 i).2
        convert H using 1
        rw [show (309:ℕ)=100+209 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (309/100:ℝ)) (m := 309) (n := 209) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay439_directCoeff j) (localReplay439_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay439_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay439_tree.sound_of_rows hCore ranges localReplay439_tree_checked

theorem exclude300Mixed399Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (399:Fin 409)).1 (representativePattern (399:Fin 409)).2) : False := by
  rw [show representativePattern (399:Fin 409)=(localReplay439_model.core.orders,localReplay439_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay439_model.core.parameters.k:ℝ) (localReplay439_model.core.parameters.A:ℝ)
      (localReplay439_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay439_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay439_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay439_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)+(localReplay439_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)+(((1762136643401/10000000000000:ℚ):ℚ):ℝ)=(14285962253251/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (77/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(250476512197/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(77/25:ℚ)) ⟨250476512197, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14285962253251/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(77/25:ℚ)) ⟨14285962253251, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(77/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(309/100 : ℝ))≤(((5255997686161/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(309/100 : ℝ)=(76100/1674471 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5255997686161/5000000000000:ℚ)) (p:=(76100/1674471:ℚ)) ⟨3, 2, 1⟩ ⟨5255997686161, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay439_model.core.signs i (localReplay439_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed399Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(309/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5255997686161/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end


section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay440_supportWords : Array ℕ := #[858776143947439678137880265232466464551311346952330297909544324840811686630463488779013628994056544828498726336113615964110950765060251126640079334681987018560548724749600116886659599788197261998349914912746119026649833157796200232395452432464074075863482374095593663656679862790038999564493044449739805440276944230695954122809668737648263619849744164333249320305387567589907066541985691695216878748372067383202345,
  893115147787917254902914856498943550503059758353600779819253058471960557676658693545801233656551285419291790384082485194221410059850028300326986222897676391570179937102660773409033247879209447711074124385565105898220771918366016087927229478682216119066205415708422981397637469090480982171778248749323834414766340513324472427805936852037203124382573994566520161624345447567538284319265136219290201429823342381098248,
  181361500063392949198333920132560067940493313412298366144542972596948625225835598676958673290985568311351316978422319965390622032095219635036627006011810536508250829928649041773298531472559915277484632446544276528394811312808845868375349637153974091381334051183471076167214084346270734916588994725084264671652063038332378221660389902003625574202761383565568191813183491856679435058938739855578246036005391486042734,
  44354258574698683635394270]

private def localReplay440_model : ClippedChartReplay 64 49 12 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay440_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9722967182619/10000000000000:ℚ),(40182659451/312500000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9722967182619/10000000000000:ℚ),(40182659451/312500000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(318673664229/2500000000000:ℚ),(149744668327/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(535330647669/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay440_tree : ClippedChartTree 49 12 1 :=
  .split 1 false
  (.split 2 false
  (.split 1 true
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3249199789077679619237901781196572524967611830396906224464103848833571427239388927541516476681713037923408416930077719569413314018782372454301062189797656097815660443600982534752887558768481047682207738177924019296380259708688193970645028235063424 (-116947555349912960469/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3223890246326566096573475854847823220863551651827708675415369260696317052875813051428565623839207553547118817327243950012299941662963931185813306181471167158640728391522045143082339893881189175860288028324141162050668284857524112507817689310412928 (-92829274235628679773/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3234924455772550609992578151677356598990902884522746759354779508471048818383507080500626073731126259099112992074094268729945164472501139953265040921090827270372660989445408946976550536547940597268201784127491680658062765323152776173133153923596416 (-186293994998397309/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3200118722779486955051116542418494591261865381304205800755957601972779131789981792829621462581486914849618451903545814474526968173702282891460495411114156345250016626852363195225007441721529772421596087051168852539527509875780318383589288810258688 (-184289583898294454283/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3092142575284471170509888325950064370958119059517259455064653351672638221329499591325325444637402166128582354691854385632623023432137455153864144793284235820538573073093066682357259378222822466594184797871032301574325754279308732808850542081450112 (-89035708284937581/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3109978654343689332394214183621590650481987597998717098723499898197554870623661247684430699439786730171524308163684231665926925227280014365316336193173922969312097662998088739459116476105099895299881803803000843752062951871151386045745483567726857 (-179098567650631617/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3187615023605925187145012014955524788801134338064936742543263654170576640279845408559683429091279082646130942548651652470142601608156009353893837760604369716126583281082251825511570990053199152027574417022853911503199386177924369176511871737172098 (-183569520900512349/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3247851078970904090451991083141314912877528684547293984165051481332012930010037217409975177483429439007613940389532505469765765568988964997698606502538953740308027852630250593448078326349423866111617271614729051422461260573150449913970436516032642 (-1870384113452938017147/500000000000000000000:ℚ) true))

private theorem localReplay440_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay440_model.capPower j) (localReplay440_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def localReplay440_directCaps : Array ℕ := #[600479858713197666934864, 492145715874391599678394, 492628519936810866541199, 587896746521615608646326, 530101819173054725528254, 730027919950751963010233, 757033322542400895904173, 568869273268587807711434, 770891854513314297802726, 587238301520039429514353, 456474702306386157902265, 610685304839970611153519, 530782890444392564845846, 706872626677125788745034, 761853741562819442370492, 462011500449999704120379, 887687269235815493456475, 480270930770139471557365, 441281178791949994110165, 637906031392645546834360, 852499150006156977977312, 423047471329096841691956, 367870739632464073271100, 632984316468234692530529, 625600431590111483475823, 936812768220851700505349, 483668770855808811722177, 573859726024502120040496, 964347957767715590971988, 375040381103296157755878, 519424107824131874947865, 560967977314906062893706, 287123016876257826630802, 906012610234566398245683, 1254122922281031586498003, 400994679446688334658659, 97315532297624399599142, 176577210522274503480477, 98785796102838284154295, 375976620879172320519920, 884536589096593705742555, 549467316511574563676394, 408932306016846197439602, 1238792057160220545605966, 137669245037628834802436, 38856901149989427580888, 393032457887814107643735, 1074829159448680350270088, 723123071898562656841318]

private def localReplay440_directCoeff (j : Fin 49) (i : Fin 3) : ℤ :=
  let code := localReplay440_supportWords[j.val/16]! >>> (86*(j.val%16))
  (((code >>> (2+28*i.val)) % (2^28)):ℤ)-100000000

private def localReplay440_directUpper (j : Fin 49) (i : Fin 3) : ℕ :=
  (localReplay440_directCaps[j.val]! >>> (27*i.val)) % (2^27)

private abbrev localReplay440_directValid (j : Fin 49) : Prop :=
  (∀ i : Fin 3, (localReplay440_directCoeff j i).natAbs≤100000000 ∧
    (localReplay440_directCoeff j i).natAbs^31≤(100000000:ℕ)^10*(localReplay440_directUpper j i)^21) ∧
  localReplay440_directUpper j 0 + localReplay440_directUpper j 1 + localReplay440_directUpper j 2≤100000000

private theorem localReplay440_support_checked : ∀ j, localReplay440_directValid j := by
  decide +kernel

private theorem localReplay440_tree_checked : localReplay440_tree.check localReplay440_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed399Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay440_model.core.parameters p X localReplay440_model.core.orders localReplay440_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay440_model.core.signs i (localReplay440_model.core.orders i 0))
    (bank : ∀ j,(localReplay440_model.bank j).eval (chartPoint p X)≤(localReplay440_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay440_model.core.orders localReplay440_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ClippedRowsHold localReplay440_model p (309/100:ℚ) X := by
    refine ⟨chart,by norm_num,(by simpa using hL),localReplay440_cap_checked,mainPos,bank,?_,?_⟩
    · simp only [localReplay440_model,asRow,Row.eval]
      simp
    · intro j
      apply lpSupportRow_of_norm_support
      intro x
      have h := localReplay440_support_checked j
      have power (i : Fin 3) :
          (localReplay440_directCoeff j i).natAbs^31 * (100000000:ℕ)^21 ≤
            (localReplay440_directUpper j i)^21 * (100000000:ℕ)^31 := by
        have H := Nat.mul_le_mul_right ((100000000:ℕ)^21) (h.1 i).2
        convert H using 1
        rw [show (31:ℕ)=10+21 from rfl,pow_add]
        ac_rfl
      have bound := integer_support_interval (b := (31/10:ℝ)) (m := 31) (n := 21) (D := 100000000)
        (by norm_num) (by norm_num) pPositive (by norm_num) hU (by norm_num)
        (localReplay440_directCoeff j) (localReplay440_directUpper j) (fun i => (h.1 i).1) power h.2 x
      change (∑ i : Fin 3, (((localReplay440_directCoeff j i : ℚ)/100000000 : ℚ) : ℝ)*x i) ≤ lpNorm p x
      norm_num only [Nat.cast_ofNat] at bound
      simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using bound
  exact localReplay440_tree.sound_of_rows hCore ranges localReplay440_tree_checked

theorem exclude300Mixed399Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (399:Fin 409)).1 (representativePattern (399:Fin 409)).2) : False := by
  rw [show representativePattern (399:Fin 409)=(localReplay440_model.core.orders,localReplay440_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay440_model.core.parameters.k:ℝ) (localReplay440_model.core.parameters.A:ℝ)
      (localReplay440_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay440_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay440_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay440_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)+(localReplay440_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)+(((1754773149297/10000000000000:ℚ):ℚ):ℝ)=(7134740426309/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (309/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12514707703321/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(309/100:ℚ)) ⟨12514707703321, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7134740426309/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(309/100:ℚ)) ⟨7134740426309, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(309/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(31/10 : ℝ))≤(((5262012980139/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(31/10 : ℝ)=(7810/167989 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5262012980139/5000000000000:ℚ)) (p:=(7810/167989:ℚ)) ⟨3, 2, 1⟩ ⟨5262012980139, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay440_model.core.signs i (localReplay440_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed399Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(31/10 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5262012980139/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (61/20:ℝ) ≤ p) (hb : p ≤ (31/10:ℝ)) (j : Fin 2)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![397,399] : Fin 2 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (153/50 : ℝ) with hi0 | lo0
    · exact ProjectionCase397.exclude300Mixed397Ordinary61d20To153d50Projection ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (307/100 : ℝ) with hi1 | lo1
    · exact ProjectionCase397.exclude300Mixed397Ordinary153d50To307d100Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact ProjectionCase397.exclude300Mixed397Ordinary307d100To77d25Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (309/100 : ℝ) with hi3 | lo3
    · exact ProjectionCase397.exclude300Mixed397Ordinary77d25To309d100Projection lo2.le hi3 ordinary P state.negative chart
    exact ProjectionCase397.exclude300Mixed397Ordinary309d100To31d10Projection lo3.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (153/50 : ℝ) with hi0 | lo0
    · exact ProjectionCase399.exclude300Mixed399Ordinary61d20To153d50Projection ha hi0 ordinary P state.negative chart
    rcases le_or_gt p (307/100 : ℝ) with hi1 | lo1
    · exact ProjectionCase399.exclude300Mixed399Ordinary153d50To307d100Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (77/25 : ℝ) with hi2 | lo2
    · exact exclude300Mixed399Ordinary307d100To77d25Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (309/100 : ℝ) with hi3 | lo3
    · exact exclude300Mixed399Ordinary77d25To309d100Projection lo2.le hi3 ordinary P state.negative chart
    exact exclude300Mixed399Ordinary309d100To31d10Projection lo3.le hb ordinary P state.negative chart

#print axioms solution
