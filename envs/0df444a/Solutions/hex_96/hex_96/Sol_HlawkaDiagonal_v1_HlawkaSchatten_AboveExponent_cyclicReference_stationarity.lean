-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.cyclicReference_stationarity
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:38:04.685726+00:00
-- url     : https://prove2.me/submissions/6e31cf2f-f6bd-4950-917a-a3ddb86a617d

import Definitions.hex_5d.hex_45.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_CostValues
import Definitions.hex_89.hex_6e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Cyclic_ReferenceData
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_b1.hex_33.Def_HlawkaSchatten_DiagonalConstruction_CyclicWitness
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Definitions.hex_1b.hex_9c.Def_HlawkaSchatten_ScalarBregman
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
import Theorems.hex_10.hex_c9.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_normSlope_eq_unitGradient
import Theorems.hex_cf.hex_f2.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_cyclicReference_norms
import Theorems.hex_40.hex_d0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_hasDerivAt_cyclicCostPerInput
import Theorems.hex_12.hex_e5.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_reference_pair_shape
import Theorems.hex_97.hex_57.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_cyclicA_pos
import Theorems.hex_24.hex_3a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_hasDerivAt_lpNorm_line
import Theorems.hex_96.hex_e1.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicX
import Theorems.hex_81.hex_5d.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXY
import Theorems.hex_0c.hex_e0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_cyclicXYZ
import Theorems.hex_ad.hex_25.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_pos
import Theorems.hex_b7.hex_5e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_zero
import Theorems.hex_df.hex_3b.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_eq_lpNorm_rpow
import Theorems.hex_bc.hex_f3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_powerSum_root_pred
import Theorems.hex_65.hex_c3.Thm_HlawkaDiagonal_v1_HlawkaSchatten_powerGradient_neg
import Theorems.hex_a8.hex_26.Thm_HlawkaSchatten_powerGradient_mul_self

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set Filter
open scoped Topology
private noncomputable def cyclicResidual (p ell t : ℝ) : ℝ :=
  (2 - ell) * (3 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t)) +
    ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t + _root_.HlawkaSchatten.DiagonalConstruction.cyclicY t + _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ t) -
      3 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX t + _root_.HlawkaSchatten.DiagonalConstruction.cyclicY t)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set Filter
open scoped Topology
private theorem norm_line_gradient {p : ℝ} (hp : 2 < p)
    (v h : Fin 3 → ℝ) (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) :
    HasDerivAt (fun t : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (v + t • h))
      (∑ i, _root_.HlawkaSchatten.powerGradient p (v i / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) * h i) 0 := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hvne : v ≠ 0 := by
    intro hz
    rw [hz, lpNorm_zero hp0] at hv
    exact (lt_irrefl 0) hv
  have hd := hasDerivAt_lpNorm_line hp1 v h 0 (by simpa using hvne)
  simpa only [zero_smul, add_zero, normSlope_eq_unitGradient hp v h hv] using hd
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set Filter
open scoped Topology
private theorem unit_gradient_euler {p : ℝ} (hp : 2 < p)
    (v : Fin 3 → ℝ) (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) :
    (∑ i, _root_.HlawkaSchatten.powerGradient p (v i / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) * v i) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
  have hp0 : 0 < p := by linarith
  have hpair : _root_.HlawkaSchatten.DiagonalConstruction.powerPair p v v = _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v := by
    unfold _root_.HlawkaSchatten.DiagonalConstruction.powerPair _root_.HlawkaSchatten.DiagonalConstruction.powerSum
    apply Finset.sum_congr rfl
    intro i _
    change _root_.HlawkaSchatten.powerGradient p (v i) * v i = |v i| ^ p
    rw [_root_.HlawkaSchatten.powerGradient_mul_self hp0]
    unfold _root_.HlawkaSchatten.powerPotential
    field_simp [hp0.ne']
  rw [← normSlope_eq_unitGradient hp v v hv]
  unfold _root_.HlawkaSchatten.DiagonalConstruction.normSlope
  rw [powerSum_root_pred hp0, hpair, powerSum_eq_lpNorm_rpow hp0]
  have hpow : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
    calc
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ ((p - 1) + 1) := by congr 1; ring
      _ = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1) * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
        rw [Real.rpow_add hv, Real.rpow_one]
  rw [hpow]
  simp [(Real.rpow_pos_of_pos hv (p - 1)).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set Filter
open scoped Topology
private theorem cyclic_tangent_identities_of_jet {p tau : ℝ} (hp : 2 < p) (ell : ℝ)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1)
    (hcost : cyclicCostPerInput p ell tau = 0)
    (hslope : cyclicCostSlope p ell tau = 0) :
    let a := 1 / (3 : ℝ) ^ (1 / p)
    let u := 1 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau
    let d := tau * u
    let r := (1 - tau) / 2
    let C := 2 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau
    ((2 - ell) * _root_.HlawkaSchatten.powerGradient p (-d) + ell * _root_.HlawkaSchatten.powerGradient p a =
      2 * _root_.HlawkaSchatten.powerGradient p (r * C)) ∧
    ((2 - ell) * _root_.HlawkaSchatten.powerGradient p u + ell * _root_.HlawkaSchatten.powerGradient p a =
      _root_.HlawkaSchatten.powerGradient p C + _root_.HlawkaSchatten.powerGradient p (r * C)) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have ht0 : 0 ≤ tau := by linarith [ht.1]
  have htwo : 0 < 2 - tau := by linarith [ht.2]
  let a := 1 / (3 : ℝ) ^ (1 / p)
  let u := 1 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau
  let d := tau * u
  let r := (1 - tau) / 2
  let C := 2 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau
  change ((2 - ell) * _root_.HlawkaSchatten.powerGradient p (-d) + ell * _root_.HlawkaSchatten.powerGradient p a =
    2 * _root_.HlawkaSchatten.powerGradient p (r * C)) ∧
    ((2 - ell) * _root_.HlawkaSchatten.powerGradient p u + ell * _root_.HlawkaSchatten.powerGradient p a =
      _root_.HlawkaSchatten.powerGradient p C + _root_.HlawkaSchatten.powerGradient p (r * C))
  let vx := _root_.HlawkaSchatten.DiagonalConstruction.cyclicX tau
  let vp := _root_.HlawkaSchatten.DiagonalConstruction.cyclicX tau + _root_.HlawkaSchatten.DiagonalConstruction.cyclicY tau
  let vt := _root_.HlawkaSchatten.DiagonalConstruction.cyclicX tau + _root_.HlawkaSchatten.DiagonalConstruction.cyclicY tau + _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ tau
  have hnx : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vx = _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau := lpNorm_cyclicX ht0
  have hnp : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vp = _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau := lpNorm_cyclicXY p tau
  have hnt : _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vt = (3 : ℝ) ^ (1 / p) * (2 - tau) := by
    simpa only [abs_of_pos htwo] using lpNorm_cyclicXYZ hp0 tau
  have hxpos : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vx := by rw [hnx]; exact cyclicA_pos ht0
  have hpvec : vp = ![1 - tau, 1 - tau, 2] := by
    ext i
    fin_cases i <;> simp [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq, vp, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY] <;> ring
  have hpne : vp ≠ 0 := by
    intro h
    have h2 := congrFun h 2
    rw [hpvec] at h2
    norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq] at h2
  have hppos : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vp := lpNorm_pos hp0 hpne
  have htvec : vt = fun _ => 2 - tau := by
    ext i
    fin_cases i <;> simp [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq, vt, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY, _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ] <;> ring
  have htpos : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vt := by rw [hnt]; positivity
  let jd := _root_.HlawkaSchatten.powerGradient p (-tau / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau)
  let ju := _root_.HlawkaSchatten.powerGradient p (1 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau)
  let jo := _root_.HlawkaSchatten.powerGradient p ((1 - tau) / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau)
  let jc := _root_.HlawkaSchatten.powerGradient p (2 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau)
  let ja := _root_.HlawkaSchatten.powerGradient p ((2 - tau) / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vt)
  have hdx : HasDerivAt (fun s : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX (tau + s))) (-jd) 0 := by
    have h := norm_line_gradient hp vx (![-1, 0, 0] : Fin 3 → ℝ) hxpos
    rw [hnx] at h
    convert h using 1 <;> try rfl
    · funext s
      congr 1
      ext i
      fin_cases i <;> simp [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq, vx, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX]
      ring
    · simp [jd, vx, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, Fin.sum_univ_three]
  have hdp : HasDerivAt (fun s : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX (tau + s) + _root_.HlawkaSchatten.DiagonalConstruction.cyclicY (tau + s)))
      (-2 * jo) 0 := by
    have h := norm_line_gradient hp vp (![-1, -1, 0] : Fin 3 → ℝ) hppos
    rw [hnp] at h
    convert h using 1 <;> try rfl
    · funext s
      congr 1
      ext i
      fin_cases i <;> simp [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq, vp, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY] <;> ring
    · simp [jo, hpvec, Fin.sum_univ_three]
      ring
  have hdt : HasDerivAt (fun s : ℝ => _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p
      (_root_.HlawkaSchatten.DiagonalConstruction.cyclicX (tau + s) + _root_.HlawkaSchatten.DiagonalConstruction.cyclicY (tau + s) + _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ (tau + s))) (-3 * ja) 0 := by
    have h := norm_line_gradient hp vt (fun _ : Fin 3 => (-1 : ℝ)) htpos
    convert h using 1 <;> try rfl
    · funext s
      congr 1
      ext i
      fin_cases i <;> simp [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq, vt, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, _root_.HlawkaSchatten.DiagonalConstruction.cyclicY, _root_.HlawkaSchatten.DiagonalConstruction.cyclicZ] <;> ring
    · simp [ja, htvec]
  have hf : HasDerivAt (fun s : ℝ => cyclicResidual p ell (tau + s))
      (-3 * ((2 - ell) * jd + ell * ja - 2 * jo)) 0 := by
    convert ((hdx.const_mul (3 * (2 - ell))).add (hdt.const_mul ell)).sub
      (hdp.const_mul 3) using 1 <;> try rfl
    · funext s
      dsimp only [cyclicResidual, Pi.add_apply, Pi.sub_apply]
      ring
    · ring
  have hfzero : cyclicResidual p ell tau = 0 := by
    have heq : cyclicResidual p ell tau = 3 * cyclicCostPerInput p ell tau := by
      unfold cyclicResidual cyclicCostPerInput
      rw [lpNorm_cyclicX ht0, lpNorm_cyclicXYZ hp0, lpNorm_cyclicXY,
        abs_of_pos htwo]
      ring
    rw [heq, hcost, mul_zero]
  have hpath : Tendsto (fun s : ℝ => tau + s) (𝓝 0) (𝓝 tau) := by
    have hh : ContinuousAt (fun s : ℝ => tau + s) 0 :=
      continuousAt_const.add continuousAt_id
    simpa only [add_zero] using hh.tendsto
  have hmem : ∀ᶠ s : ℝ in 𝓝 0, tau + s ∈ Icc (1 / 2 : ℝ) 2 :=
    hpath.eventually (Icc_mem_nhds ht.1 (by linarith [ht.2]))
  have hjet : HasDerivAt (fun s : ℝ => cyclicCostPerInput p ell (tau + s))
      (cyclicCostSlope p ell tau) 0 := by
    have hd := (hasDerivAt_cyclicCostPerInput hp ell (t := tau + 0)
      (by linarith [ht.1])).comp 0 ((hasDerivAt_id (0 : ℝ)).const_add tau)
    simpa only [add_zero, Function.comp_def, id_eq, mul_one] using hd
  have hreplace : (fun s : ℝ => cyclicResidual p ell (tau + s)) =ᶠ[𝓝 0]
      (fun s : ℝ => 3 * cyclicCostPerInput p ell (tau + s)) := by
    filter_upwards [hmem] with s hs
    unfold cyclicResidual cyclicCostPerInput
    rw [lpNorm_cyclicX (by linarith [hs.1]), lpNorm_cyclicXYZ hp0,
      lpNorm_cyclicXY, abs_of_nonneg (sub_nonneg.mpr hs.2)]
    ring
  have hzeroD : HasDerivAt (fun s : ℝ => cyclicResidual p ell (tau + s)) 0 0 := by
    have hd := (hjet.const_mul 3).congr_of_eventuallyEq hreplace
    simpa only [hslope, mul_zero] using hd
  have hd0 := hzeroD.unique hf
  have hdiag : (2 - ell) * jd + ell * ja - 2 * jo = 0 := by linarith
  have ex : -tau * jd + 2 * ju = _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau := by
    have h := unit_gradient_euler hp vx hxpos
    rw [hnx] at h
    simp [vx, _root_.HlawkaSchatten.DiagonalConstruction.cyclicX, jd, ju, Fin.sum_univ_three] at h ⊢
    nlinarith only [h]
  have ep : 2 * (1 - tau) * jo + 2 * jc = _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau := by
    have h := unit_gradient_euler hp vp hppos
    rw [hnp] at h
    simp [hpvec, jo, jc, Fin.sum_univ_three] at h ⊢
    nlinarith only [h]
  have et : 3 * (2 - tau) * ja = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vt := by
    have h := unit_gradient_euler hp vt htpos
    simpa [htvec, ja, Fin.sum_univ_three, mul_comm, mul_left_comm, mul_assoc] using h
  have hc : (2 - ell) * (3 * (-tau * jd + 2 * ju)) +
      ell * (3 * (2 - tau) * ja) - 3 * (2 * (1 - tau) * jo + 2 * jc) = 0 := by
    rw [ex, ep, et]
    have hh := hfzero
    change (2 - ell) * (3 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vx) + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vt -
      3 * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p vp = 0 at hh
    simpa only [hnx, hnp] using hh
  have hoff : (2 - ell) * ju + ell * ja - jc - jo = 0 := by
    linear_combination (1 / 6 : ℝ) * hc + (tau / 2) * hdiag
  have hja : ja = _root_.HlawkaSchatten.powerGradient p a := by
    dsimp [ja, a]
    congr 1
    rw [hnt]
    field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (1 / p)).ne', htwo.ne']
  have hjd : jd = _root_.HlawkaSchatten.powerGradient p (-d) := by
    dsimp [jd, d, u]
    congr 1
    ring
  have hjo : jo = _root_.HlawkaSchatten.powerGradient p (r * C) := by
    dsimp [jo, r, C]
    congr 1
    field_simp [(hnp ▸ hppos).ne']
  have hjc : jc = _root_.HlawkaSchatten.powerGradient p C := rfl
  constructor
  · rw [← hjd, ← hja, ← hjo]
    linarith only [hdiag]
  · change (2 - ell) * ju + ell * _root_.HlawkaSchatten.powerGradient p a = _root_.HlawkaSchatten.powerGradient p C + _root_.HlawkaSchatten.powerGradient p (r * C)
    rw [← hja, ← hjc, ← hjo]
    linarith only [hoff]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Set
theorem _root_.solution {p tau : ℝ} (hp : 2 < p) (ell : ℝ)
    (ht : tau ∈ Ioo (1 / 2 : ℝ) 1)
    (hcost : cyclicCostPerInput p ell tau = 0) (hslope : cyclicCostSlope p ell tau = 0) :
    ∀ i m : Fin 3,
      (2 - ell) * _root_.HlawkaSchatten.powerGradient p (cyclicReference p tau i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau i)) +
        ell * _root_.HlawkaSchatten.powerGradient p (stationarityTotal (cyclicReference p tau) m /
          _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal (cyclicReference p tau))) =
      _root_.HlawkaSchatten.powerGradient p (stationarityPair (cyclicReference p tau) (projectionNext i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) (projectionNext i))) +
      _root_.HlawkaSchatten.powerGradient p (stationarityPair (cyclicReference p tau) (projectionPrev i) m /
        _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) (projectionPrev i))) := by
  rcases cyclicReference_norms hp ht with ⟨hc, _hn, _hP, htotal, hT, hn, hP⟩
  have ha : 0 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau := cyclicA_pos (by linarith [ht.1])
  have hb : 0 < _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau := by unfold _root_.HlawkaSchatten.DiagonalConstruction.cyclicB; positivity
  let a := 1 / (3 : ℝ) ^ (1 / p)
  let u := 1 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicA p tau
  let d := tau * u
  let r := (1 - tau) / 2
  let C := 2 / _root_.HlawkaSchatten.DiagonalConstruction.cyclicB p tau
  have hjet := cyclic_tangent_identities_of_jet hp ell ht hcost hslope
  change ((2 - ell) * _root_.HlawkaSchatten.powerGradient p (-d) + ell * _root_.HlawkaSchatten.powerGradient p a =
    2 * _root_.HlawkaSchatten.powerGradient p (r * C)) ∧
    ((2 - ell) * _root_.HlawkaSchatten.powerGradient p u + ell * _root_.HlawkaSchatten.powerGradient p a =
      _root_.HlawkaSchatten.powerGradient p C + _root_.HlawkaSchatten.powerGradient p (r * C)) at hjet
  have hU (i m : Fin 3) : cyclicReference p tau i m / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (cyclicReference p tau i) =
      (if i = m then -d else u) := by
    rw [hn i]
    unfold cyclicReference cyclicReferenceInputLength
    by_cases him : i = m
    · simp only [if_pos him]
      dsimp only [d, u]
      field_simp [hc.ne', ha.ne']
    · simp only [if_neg him]
      dsimp only [u]
      field_simp [hc.ne', ha.ne']
  have hB (i m : Fin 3) : stationarityPair (cyclicReference p tau) i m /
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair (cyclicReference p tau) i) =
      (if i = m then C else r * C) := by
    rw [hP i, reference_pair_shape]
    unfold cyclicReferencePairLength
    by_cases him : i = m
    · simp only [if_pos him]
      dsimp only [C]
      field_simp [hc.ne', hb.ne']
    · simp only [if_neg him]
      dsimp only [r, C]
      field_simp [hc.ne', hb.ne']
  intro i m
  rw [hU i m, hB (projectionNext i) m, hB (projectionPrev i) m, hT, htotal]
  simp only [div_one]
  fin_cases i <;> fin_cases m <;> simp only [projectionNext, projectionPrev, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.mk.injEq]
  all_goals first
    | simpa [a, two_mul, add_comm] using hjet.1
    | simpa [a, add_comm] using hjet.2
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
