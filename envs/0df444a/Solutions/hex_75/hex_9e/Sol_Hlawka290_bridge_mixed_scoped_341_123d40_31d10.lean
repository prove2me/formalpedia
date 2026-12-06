-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_341_123d40_31d10
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T19:19:51.292511+00:00
-- url     : https://prove2.me/submissions/fe59a683-4eb5-4ecc-a9a3-cb5c8f2b9bc2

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
private theorem localReplay88_rateCell0 (p : ℝ) (ha : (307/100 : ℝ)≤p) (hb : p≤(77/25 : ℝ)) :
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
    exact localReplay88_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay88_anchorFacts.1 localReplay88_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(307/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(27967/40000 : ℝ))).trans localReplay88_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP77D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10232236884674, 10232236884677), (10466197917881, 10466197917884), (10701869484937, 10701869484940),
  (10939238281024, 10939238281027), (11178291299661, 11178291299664), (11419015821777, 11419015821780), (11661399405325, 11661399405328),
  (11905429875426, 11905429875429), (12151095314977, 12151095314980), (12398384055734, 12398384055737), (12647284669808, 12647284669811),
  (12897785961562, 12897785961565), (13149876959892, 13149876959895), (13403546910850, 13403546910853), (13658785270616, 13658785270619),
  (13915581698771, 13915581698774), (14173926051870, 14173926051873), (14433808377302, 14433808377305), (14695218907406, 14695218907409),
  (14958148053841, 14958148053844), (15222586402193, 15222586402196), (15488524706804, 15488524706807), (15755953885814, 15755953885817),
  (16024865016404, 16024865016407), (16295249330233, 16295249330236), (16567098209049, 16567098209052), (16840403180480, 16840403180483),
  (17115155913981, 17115155913984), (17391348216942, 17391348216945), (17668972030942, 17668972030945), (17948019428140, 17948019428143),
  (18228482607807, 18228482607810), (18510353892980, 18510353892983), (18793625727238, 18793625727241), (19078290671598, 19078290671601),
  (19364341401519, 19364341401522), (19651770704007, 19651770704010), (19940571474834, 19940571474837), (20230736715837, 20230736715840),
  (20522259532323, 20522259532326), (20815133130556, 20815133130559), (21109350815325, 21109350815328), (21404905987602, 21404905987605),
  (21701792142269, 21701792142272), (22000002865925, 22000002865928), (22299531834757, 22299531834760), (22600372812490, 22600372812493),
  (22902519648389, 22902519648392), (23205966275336, 23205966275339), (23510706707959, 23510706707962), (23816735040823, 23816735040826),
  (24124045446675, 24124045446678), (24432632174739, 24432632174742), (24742489549073, 24742489549076), (25053611966959, 25053611966962),
  (25365993897360, 25365993897363), (25679629879400, 25679629879403), (25994514520913, 25994514520916), (26310642497010, 26310642497013),
  (26628008548706, 26628008548709), (26946607481576, 26946607481579), (27266434164448, 27266434164451), (27587483528143, 27587483528146),
  (27909750564236, 27909750564239)
]

def supportGrid310SharedP77D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP77D25N64[i.val]!⟩

theorem supportGridValid310SharedP77D25N64 : supportGrid310SharedP77D25N64.Valid (77/52:ℚ) (77/52:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay425_supportWords : Array ℕ := #[524555815079207129922828006955127491006814452240515616997189742359462289540687706569461872218901202308853655732463021933817223738118692157481063609273725486278177927552549687838009934861670382521349841607723317115646442516158550277618409049910175829995809663698669156873761487454049501671202900313125984753729544849762719345052251629821648927607376838262382839798773046291815835437619268700874098531950532579255127,
  937846266569632354591172607630863386673083088730364185321958077716300500795903417532661410234079140758927489973811972231301390536961629888275262982888941558472470875631516889405700391720512775679365111953644011017000963721719591038216263852567769975251919970671946556310077843384972206436740744237212744629343231449657489620554598484438120494657817966967582864777355324006771480730978383355861399586178682095406389,
  782108626298681593018728628687976636522989976947231083034630230639454181929177079135908497862750925387927157346573027382337818967249315384269249277540730794036486301651768626682979588987956528065657410056705]

private def localReplay425_model : ClippedChartReplay 64 40 11 1 where
  core := ⟨⟨(4469/4000:ℚ),(1221033/500000:ℚ),(27967/40000:ℚ),(2533009624571/10000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP77D25N64 (by decide) (77/52:ℚ) localReplay425_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(45969804877/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9462384491767/10000000000000:ℚ),(583585313111/2500000000000:ℚ),(9107689203/500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10720632010019/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8213528713093/10000000000000:ℚ),(2159740455739/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(373269168831/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(5958582189/125000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(64085028191/156250000000:ℚ),(-665044446047/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(64085028191/156250000000:ℚ),(765608667553/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(253300962457/1000000000000:ℚ),(884780311333/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7138693772801/10000000000000:ℚ),(3234575396031/5000000000000:ℚ),(347362841187/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(141799868019/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(141799868019/10000000000000:ℚ),(141799868019/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(238159499511/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(238159499511/2000000000000:ℚ),(238159499511/2000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(-10499835488609/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10499835488609/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay425_tree : ClippedChartTree 40 11 1 :=
  .split 1 false
  (.split 2 false
  (.split 0 true
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3214443545254234880073684190267919371405951155209224695141104752288782260104366149030559920881681432965059289503670952003177538587550525426247348646973505234305459462191097188548191397037965651067421789408881454314824156124694436479807618945237248 (-18511453425911531187/5000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3122969743697204250083818370068690230967002115339986559146967210957666903741758259426367233565850123945700365901554070958912587272542599295386795315966628590592411728515792823196825230219721668483840599963664653245821215900719386299501813858230400 (-17984670354509997/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2970235643292600586761330668055655272866818164399139290250619319159924319318965284980162438285610893206700711656748959367959398883032708669868988852457508557760378739431714681254397820328532735658392109932127736582313348974066472841910610806710400 (-68420398868625387/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3015041001617297264030401443157059817001859820351558014642161243006719790123003277583723090057067470724418228699340898764364703228772023785915784079500165714376815587823522227627675610287111421731209948117404070509707030833097172860972415574683776 (-1736312654101377/500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3203635683641928929485310386204522925368051502712239107826780857677787440466746018411445769487422937133243801980341215792643721669713322177941375407940629366550275904518695032825672919472710514208129041937853845411519809660837360318475124076839174 (-115307575285518428589/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3042461570015838984083729771708259355948066788831080383788708207100899226715267112124878472997944457220606246451305397100624369884935299245038624002605977349313045879708504559579982467866990816228822462419683647817521523898636642517300801273589888 (-70084148750186349/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3003651095276408972068580328861577437341990153680385400273956446774232487166242222626360369121165426879261250908268936201769430852835514144030342144529088304545909388262486220607668189069737049229699692225666892264335220658910855897844644834447490 (-69190135647422487/20000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2993942336027479003599655599864746296706022450340058163378337430431684055708151433235202934149294056273783191000753266905940660417478224848129227830688241030034853725138758777569196167148994805610804701382604924229620221738884917987650198524481664 (-8620811298979179/2500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3200453425847699839814010041868335319991268540637166265773210661426119297637721520402930602739179658904497573885902806156912389582690472948712085027981777246597368112258481963308704364368378997117533574335526236311594338320460474250761599104876809 (-73723543986289119/20000000000000000:ℚ) true))

private theorem localReplay425_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay425_model.capPower j) (localReplay425_model.caps j) (307/100:ℚ) := by
  decide +kernel

private def localReplay425_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤40) (j : Fin n) :
    Fin 40 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay425_supportThrough32 : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay425_model.core.support (localReplay425_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_supportThrough40 : ∀ j : Fin 8,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  have packed : ∀ j : Fin 8,((localReplay425_model.core.support (localReplay425_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay425_support_checked : ∀ j,((localReplay425_model.core.support j).witness).Valid supportGrid310SharedP77D25N64 (77/52:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay425_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay425_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h40 : j.val<40
  · let offset : Fin 8 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay425_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay425_supportThrough40 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay425_tree_checked : localReplay425_tree.check localReplay425_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary307d100To77d25ProjectionSupport16 (p : ℝ) (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay425_model.core.parameters p X localReplay425_model.core.orders localReplay425_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay425_model.core.signs i (localReplay425_model.core.orders i 0))
    (bank : ∀ j,(localReplay425_model.bank j).eval (chartPoint p X)≤(localReplay425_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay425_model.core.orders localReplay425_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(307/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay425_model.core p (307/100:ℚ) (77/25:ℚ) (77/52:ℚ) supportGrid310SharedP77D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP77D25N64,localReplay425_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay425_model,asRow,Row.eval]
    simp
  exact localReplay425_tree.sound ⟨hCore,localReplay425_cap_checked,bank⟩ ranges localReplay425_tree_checked

theorem exclude300Mixed341Ordinary307d100To77d25Projection {p : ℝ} (hL : (307/100 : ℝ)≤p) (hU : p≤(77/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay425_model.core.orders,localReplay425_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(307/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary307d100To77d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(27967/40000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(407011/500000 : ℝ)=(1221033/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay425_model.core.parameters.k:ℝ) (localReplay425_model.core.parameters.A:ℝ)
      (localReplay425_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs := by
    change OrderedChart p (((4469/4000:ℚ):ℚ):ℝ) (((1221033/500000:ℚ):ℚ):ℝ) (((27967/40000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay425_model.core.orders localReplay425_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay425_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((4469/4000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay425_model.core.parameters.A:ℝ)<3 := by
    change (((1221033/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay425_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((27967/40000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)=(12533009624571/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2533009624571/10000000000000:ℚ):ℚ):ℝ)=(12533009624571/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay425_model.core.parameters.firstTail:ℝ)+(localReplay425_model.core.parameters.secondTail:ℝ)=(14302570247237/10000000000000 : ℝ) := by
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
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay425_model.core.signs i (localReplay425_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed341Ordinary307d100To77d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay426_anchorFacts :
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
private theorem localReplay426_rateCell0 (p : ℝ) (ha : (77/25 : ℝ)≤p) (hb : p≤(309/100 : ℝ)) :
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
    exact localReplay426_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay426_anchorFacts.1 localReplay426_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(77/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(699987/1000000 : ℝ))).trans localReplay426_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP309D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10231871960860, 10231871960863), (10465457094198, 10465457094201), (10700741812306, 10700741812309),
  (10937712837191, 10937712837194), (11176357189043, 11176357189046), (11416662175299, 11416662175302), (11658615380261, 11658615380264),
  (11902204655227, 11902204655230), (12147418109107, 12147418109110), (12394244099496, 12394244099499), (12642671224173, 12642671224176),
  (12892688312992, 12892688312995), (13144284420167, 13144284420170), (13397448816893, 13397448816896), (13652170984311, 13652170984314),
  (13908440606789, 13908440606792), (14166247565492, 14166247565495), (14425581932241, 14425581932244), (14686433963630, 14686433963633),
  (14948794095394, 14948794095397), (15212652937021, 15212652937024), (15478001266578, 15478001266581), (15744830025754, 15744830025757),
  (16013130315108, 16013130315111), (16282893389500, 16282893389503), (16554110653709, 16554110653712), (16826773658220, 16826773658223),
  (17100874095177, 17100874095180), (17376403794489, 17376403794492), (17653354720086, 17653354720089), (17931718966312, 17931718966315),
  (18211488754457, 18211488754460), (18492656429414, 18492656429417), (18775214456454, 18775214456457), (19059155418126, 19059155418129),
  (19344472011260, 19344472011263), (19631157044076, 19631157044079), (19919203433402, 19919203433405), (20208604201977, 20208604201980),
  (20499352475855, 20499352475858), (20791441481893, 20791441481896), (21084864545325, 21084864545328), (21379615087415, 21379615087418),
  (21675686623194, 21675686623197), (21973072759257, 21973072759260), (22271767191648, 22271767191651), (22571763703800, 22571763703803),
  (22873056164549, 22873056164552), (23175638526204, 23175638526207), (23479504822681, 23479504822684), (23784649167697, 23784649167700),
  (24091065753011, 24091065753014), (24398748846729, 24398748846732), (24707692791653, 24707692791656), (25017892003683, 25017892003686),
  (25329340970260, 25329340970263), (25642034248867, 25642034248870), (25955966465561, 25955966465564), (26271132313555, 26271132313558),
  (26587526551837, 26587526551840), (26905144003832, 26905144003835), (27223979556100, 27223979556103), (27544028157065, 27544028157068),
  (27865284815790, 27865284815793)
]

def supportGrid310SharedP309D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP309D100N64[i.val]!⟩

theorem supportGridValid310SharedP309D100N64 : supportGrid310SharedP309D100N64.Valid (309/209:ℚ) (309/209:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay428_supportWords : Array ℕ := #[524702245427583093713621058341978964473391891176909408655962368755379337085060832233225069380504644091596053938523954474921697461446234778692506079745087691187294232930544913000822490222960429448755099929404053849059397188599808042054187402730245038046894518768567257140732359720677242819464957487117382039240010249779941960179584751292376379036837235501297120696227179859118422771123674732675237403115694009690117,
  1044793462258031813353486120714502405987789201838760948516379995598906129501008235156380978724786403109293960795186459240698123307089828266354846502075412960223735601639325188389117625617917633502247400404497238835770890265789216976800458884374306362364614103653366613077407902387475724024298193297676668696574712777019109473294264201703438007770341617093441846036660305015632456049776880998996414550026410132483849,
  11659821814470022961970762938488078441824581028900363557764264028940670373221076046525590224096622924966]

private def localReplay428_model : ClippedChartReplay 64 36 10 1 where
  core := ⟨⟨(14009/12500:ℚ),(1215459/500000:ℚ),(699987/1000000:ℚ),(50476512197/200000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP309D100N64 (by decide) (309/209:ℚ) localReplay428_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22596168539/1250000000000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9466346873591/10000000000000:ℚ),(9044460367/39062500000:ℚ),(11193337987/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10713584504463/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(645670482227/1000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(369559166809/5000000000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2523825609849/10000000000000:ℚ),(1762136643401/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(821529272377/1000000000000:ℚ),(13464165269/31250000000:ℚ),(344025337653/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(285648270227/400000000000:ℚ),(1023010360911/2500000000000:ℚ),(763178513483/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(139847667333/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(139847667333/10000000000000:ℚ),(139847667333/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩],![⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(1182572058407/10000000000000:ℚ),(1182572058407/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(-5255997686161/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5255997686161/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay428_tree : ClippedChartTree 36 10 1 :=
  .split 1 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3233083562850448425199593152513914107466939937071877570444699815648056905481886574138464748337575512234324289135478585994655773929780078499586632855990899196365817542059827357423463469049100408530892441527009694478736441585994104877813806509289728 (-1861879807300243737621/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3139046118119426575516548471802817438935095972334531109870603318354712308567006647715310825601834419804664304170016397814172708826857120429140795630375670975942865264950650425136626095836704437316786781764080127217119450197652341493333985935261824 (-180772514346589257/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2983881552500969585440284116159495794784501403038684448979604765234436138504630661259675024425828515812262456850418256764665474465205530311082170143237522766951639278719857621990024467341354436841492409227229866542542803803439338420812073274146944 (-214796054690309799/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3206233917140790875544044128849095671571217925066049438065926825362137472090177846602667907364370677194798231896877751118910477260099352827906924733985522690953783381175932378421658659244104707705257680385148087164851605597649290051896114277765248 (-230802189595372257/62500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3049154823925224445532720713793695219600206846383742613177119394039441539783752973805437764002777762289938046335518910160287980650178191235244472728806311154395659613650277105663898513046036905677726573899245448070915055242329368353131850460823812 (-21949478333852762163/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3007972177004366173085050481712538604989642947523398581193693074035243298396442187801501204563857107274552867795314691318362917797148960719833595804891079170601792302941692963063777874411976050720942189063155101498129779694975282582876089071566976 (-866120916804589173/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202700781133962713261800148940506777169999109022846579299644738628850308747317258616799979484651488844969262071112756174942311699018605403075927259021850815382741901611973844744925229591964575890785583661265293064327260351377975580600612170219648 (-922191415006993041/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3202775535827018907090761770233568230512344966905789484957974595617833325227108973909386796822290917886637269884888721730527698429461396738913141905397793100790034266882175164526890293804530494869803488244738486237492420362656245075579640509677698 (-922212948851293923/250000000000000000:ℚ) true))

private theorem localReplay428_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay428_model.capPower j) (localReplay428_model.caps j) (77/25:ℚ) := by
  decide +kernel

private def localReplay428_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤36) (j : Fin n) :
    Fin 36 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay428_supportThrough32 : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay428_model.core.support (localReplay428_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_supportThrough36 : ∀ j : Fin 4,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  have packed : ∀ j : Fin 4,((localReplay428_model.core.support (localReplay428_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay428_support_checked : ∀ j,((localReplay428_model.core.support j).witness).Valid supportGrid310SharedP309D100N64 (309/209:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay428_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay428_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h36 : j.val<36
  · let offset : Fin 4 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay428_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay428_supportThrough36 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay428_tree_checked : localReplay428_tree.check localReplay428_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary77d25To309d100ProjectionSupport16 (p : ℝ) (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay428_model.core.parameters p X localReplay428_model.core.orders localReplay428_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay428_model.core.signs i (localReplay428_model.core.orders i 0))
    (bank : ∀ j,(localReplay428_model.bank j).eval (chartPoint p X)≤(localReplay428_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay428_model.core.orders localReplay428_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(77/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay428_model.core p (77/25:ℚ) (309/100:ℚ) (309/209:ℚ) supportGrid310SharedP309D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP309D100N64,localReplay428_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay428_model,asRow,Row.eval]
    simp
  exact localReplay428_tree.sound ⟨hCore,localReplay428_cap_checked,bank⟩ ranges localReplay428_tree_checked

theorem exclude300Mixed341Ordinary77d25To309d100Projection {p : ℝ} (hL : (77/25 : ℝ)≤p) (hU : p≤(309/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay428_model.core.orders,localReplay428_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(77/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary77d25To309d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(699987/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(405153/500000 : ℝ)=(1215459/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay428_model.core.parameters.k:ℝ) (localReplay428_model.core.parameters.A:ℝ)
      (localReplay428_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs := by
    change OrderedChart p (((14009/12500:ℚ):ℚ):ℝ) (((1215459/500000:ℚ):ℚ):ℝ) (((699987/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay428_model.core.orders localReplay428_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay428_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((14009/12500:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay428_model.core.parameters.A:ℝ)<3 := by
    change (((1215459/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay428_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((699987/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)=(250476512197/200000000000 : ℝ) := by
    change (1:ℝ)+(((50476512197/200000000000:ℚ):ℚ):ℝ)=(250476512197/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay428_model.core.parameters.firstTail:ℝ)+(localReplay428_model.core.parameters.secondTail:ℝ)=(14285962253251/10000000000000 : ℝ) := by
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
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay428_model.core.signs i (localReplay428_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed341Ordinary77d25To309d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay429_anchorFacts :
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
private theorem localReplay429_rateCell0 (p : ℝ) (ha : (309/100 : ℝ)≤p) (hb : p≤(31/10 : ℝ)) :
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
    exact localReplay429_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay429_anchorFacts.1 localReplay429_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(309/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(175199/250000 : ℝ))).trans localReplay429_anchorFacts.2.2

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

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase341

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay431_supportWords : Array ℕ := #[528893216462660081307753843884704981737178751903921809362971404791544021797665128149821028682431419131003705912100071900734574639153989268978701209993000095083526451798606085517926512063483544089767844467253841261167966233192335258112109156802453302174355379926160717712002129319591222117707411343546258168464712122063302084004708968493188472215336677389467212807878878791464542639416471478534597912520810611371399,
  540146303435746758949888520697009205883174694568843301250660797107068889101248141985311395642911726657918062882389830376380129508013000529823493268909684473729492894087873867068762051449759676301331088960001240108791896009382475269484936508192607533463819670396195430434279827963518924940712292704142010520848546843494102375086077343388640403495959796273361467307891120838215227870866012293920676800998228695260701,
  69787929623772379080723629458469453939953219007869154311324356083704142214088245189184146613394020363441624802069010021898186360528693043504946824863193364]

private def localReplay431_model : ClippedChartReplay 64 38 9 1 where
  core := ⟨⟨(5621/5000:ℚ),(302493/125000:ℚ),(175199/250000:ℚ),(2514707703321/10000000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,false,true],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) localReplay431_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22214229113/1250000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4735143475807/5000000000000:ℚ),(574141506613/2500000000000:ℚ),(4402149427/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(535330647669/500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(3222144679693/5000000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(182944866917/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(62867692583/250000000000:ℚ),(1754773149297/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8217071764349/10000000000000:ℚ),(1074408984743/2500000000000:ℚ),(68144643909/1000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3571872527071/5000000000000:ℚ),(255167721661/625000000000:ℚ),(30430522519/100000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(137922343171/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(137922343171/10000000000000:ℚ),(137922343171/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩],![⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(587201718259/5000000000000:ℚ),(587201718259/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(-5262012980139/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5262012980139/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay431_tree : ClippedChartTree 38 9 1 :=
  .split 1 true
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3249811996152798482771286812430277791796959922643949745236173981234403523555452480568576240471591298954843128568387035356976355994164105199337876019020249970721314127314334464413262798030749180053150463529123517251890129844186005128982471789166848 (-233939175943691598783/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3149915528630580135944169061327744294718223112340927827509259493394877610209171234094318952309765206456223328085632573004811685209742882013355802666824438796055066178033713385699678943955948577217532089677819399002464792719270386781597312977809536 (-9069923293246137/2500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2994228539709465232919364211498288324113175478146132238268400655932513222394888324940983296065267264435777563267945393236424643537048374456176634875955150364046796247794779796503611821939065799905006666838674988750763877015619062086475808820523136 (-172432707687967539/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3220186476872278522559726399525754258958950876538535979248000832657184922768817777252238616326222772703878284812843400440256047920736406201521569036622200917864534591350684772669786194064638481310002685654661797784187837866568483767154579526377600 (-18544525721048919/5000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3043529676530874617405703636554173029629151000454978963963601246390086038712553836480797138991130616614161902175498951778380815944314710764781965255689005975514288958432409790158592520927102912109190888301549474974580002254082339146247776536014976 (-87635939652519243/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3023622189206854554220447809702463484400534260626954486056467990855843137712793753127585579946426808923430593439913115084198935420005032546245514196573946039194301162211369089415271365876342381009802160217938636081323790356797643418278325062688896 (-21765680010682617/6250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3219634802865682849018708538844691782748792855161434283340371956101763974495114238015926631757191685289948183575245640109103261105952210181833739375206693274969838436092889135316995239724173657792618462853462928783146287740570492957161395673760006 (-185413485289955337/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3214776763647359217157661187957201601901398309135591169783156101804454391901006041637877030004612391509268125334876214361664715241432731540557683758437240000249679536854126794204294334981810379792439638091306386436656628870435785470831224900493442 (-92566859413884369/25000000000000000:ℚ) true))

private theorem localReplay431_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay431_model.capPower j) (localReplay431_model.caps j) (309/100:ℚ) := by
  decide +kernel

private def localReplay431_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤38) (j : Fin n) :
    Fin 38 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay431_supportThrough32 : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay431_model.core.support (localReplay431_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_supportThrough38 : ∀ j : Fin 6,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  have packed : ∀ j : Fin 6,((localReplay431_model.core.support (localReplay431_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay431_support_checked : ∀ j,((localReplay431_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay431_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay431_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h38 : j.val<38
  · let offset : Fin 6 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay431_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay431_supportThrough38 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay431_tree_checked : localReplay431_tree.check localReplay431_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed341Ordinary309d100To31d10ProjectionSupport16 (p : ℝ) (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay431_model.core.parameters p X localReplay431_model.core.orders localReplay431_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay431_model.core.signs i (localReplay431_model.core.orders i 0))
    (bank : ∀ j,(localReplay431_model.bank j).eval (chartPoint p X)≤(localReplay431_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay431_model.core.orders localReplay431_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(309/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay431_model.core p (309/100:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay431_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay431_model,asRow,Row.eval]
    simp
  exact localReplay431_tree.sound ⟨hCore,localReplay431_cap_checked,bank⟩ ranges localReplay431_tree_checked

theorem exclude300Mixed341Ordinary309d100To31d10Projection {p : ℝ} (hL : (309/100 : ℝ)≤p) (hU : p≤(31/10 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (341:Fin 409)).1 (representativePattern (341:Fin 409)).2) : False := by
  rw [show representativePattern (341:Fin 409)=(localReplay431_model.core.orders,localReplay431_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(309/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary309d100To31d10 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(175199/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(100831/125000 : ℝ)=(302493/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay431_model.core.parameters.k:ℝ) (localReplay431_model.core.parameters.A:ℝ)
      (localReplay431_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs := by
    change OrderedChart p (((5621/5000:ℚ):ℚ):ℝ) (((302493/125000:ℚ):ℚ):ℝ) (((175199/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay431_model.core.orders localReplay431_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay431_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((5621/5000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay431_model.core.parameters.A:ℝ)<3 := by
    change (((302493/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay431_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((175199/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)=(12514707703321/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2514707703321/10000000000000:ℚ):ℚ):ℝ)=(12514707703321/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay431_model.core.parameters.firstTail:ℝ)+(localReplay431_model.core.parameters.secondTail:ℝ)=(7134740426309/5000000000000 : ℝ) := by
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
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay431_model.core.signs i (localReplay431_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed341Ordinary309d100To31d10ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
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

end HlawkaSchatten.MiddlePrimal.ProjectionCase341

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase355

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase355

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.ProjectionCase361

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

end HlawkaSchatten.MiddlePrimal.ProjectionCase361
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (123/40:ℝ) ≤ p) (hb : p ≤ (31/10:ℝ)) (j : Fin 1)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![341] : Fin 1 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (77/25 : ℝ) with hi0 | lo0
    · exact ProjectionCase341.exclude300Mixed341Ordinary307d100To77d25Projection (by linarith only [ha]) hi0 ordinary P state.negative chart
    rcases le_or_gt p (309/100 : ℝ) with hi1 | lo1
    · exact ProjectionCase341.exclude300Mixed341Ordinary77d25To309d100Projection lo0.le hi1 ordinary P state.negative chart
    exact ProjectionCase341.exclude300Mixed341Ordinary309d100To31d10Projection lo1.le hb ordinary P state.negative chart

#print axioms solution
