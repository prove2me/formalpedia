-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.uniform_volterra_riemann_error
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:52:18.765916+00:00
-- url     : https://prove2.me/submissions/1e4592b2-5a32-4b69-8dfc-d054e1ebb66f

import Theorems.hex_63.hex_c9.Thm_LoeffenRenaud2010_Bridges_uniform_grid_left_quadrature_error
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Convex.Continuous
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem solution (f z : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hz : ContinuousOn z (Ici 0))
    (T ε : ℝ) (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (h : ℝ) (N : ℕ), 0 < h → h < δ → (N : ℝ)*h ≤ T →
      |(∫ y in (0 : ℝ)..(N*h), f y * z ((N : ℝ)*h-y)) -
        h * ∑ i ∈ Finset.range N, f (i*h) * z ((N : ℝ)*h-i*h)| ≤ ε := by
  let κ := ε / (T+1)
  have hκ : 0 < κ := div_pos hε (by linarith)
  let G (p : ℝ × ℝ) := f (max 0 p.2) * z (max 0 (p.1 - p.2))
  have hf' : Continuous (fun x : ℝ => f (max 0 x)) :=
    hf.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hz' : Continuous (fun x : ℝ => z (max 0 x)) :=
    hz.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
  have hG : Continuous G := by
    exact (hf'.comp continuous_snd).mul (hz'.comp (by fun_prop))
  let I := Icc (0 : ℝ) T
  have H := (isCompact_Icc.prod isCompact_Icc : IsCompact (I ×ˢ I)).uniformContinuousOn_of_continuous
    (f := G) hG.continuousOn
  obtain ⟨δ, hδ, hdisc⟩ := Metric.uniformContinuousOn_iff.mp H κ hκ
  refine ⟨δ, hδ, ?_⟩
  intro h N hh hhd hNT
  let x : ℝ := (N : ℝ)*h
  have hx : x ∈ I := ⟨by dsimp [x]; positivity, hNT⟩
  let P (y : ℝ) := f y*z (x-y)
  have hsub (i : ℕ) (hi : i < N) : Icc ((i : ℝ)*h) (((i+1 : ℕ) : ℝ)*h) ⊆ Icc 0 x := by
    intro y hy
    refine ⟨le_trans (by positivity : 0 ≤ (i : ℝ)*h) hy.1, ?_⟩
    exact hy.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hi)) hh.le)
  have hpc : ContinuousOn P (Icc 0 x) := by
    have Hc : ContinuousOn (fun y : ℝ => x-y) (Icc 0 x) := by fun_prop
    have Hm : MapsTo (fun y : ℝ => x-y) (Icc 0 x) (Ici 0) :=
      fun _ hy => sub_nonneg.mpr hy.2
    exact (hf.mono (fun _ hy => hy.1)).mul (hz.comp Hc Hm)
  have hInt : ∀ i < N, IntervalIntegrable P volume (i*h) ((i+1 : ℕ)*h) := by
    intro i hi
    have hle : (i : ℝ)*h ≤ ((i+1 : ℕ) : ℝ)*h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hh.le
    exact (hpc.mono (hsub i hi)).intervalIntegrable_of_Icc hle
  have hosc : ∀ i < N, ∀ y ∈ Icc ((i : ℝ)*h) (((i+1 : ℕ) : ℝ)*h), |P y - P (i*h)| ≤ κ := by
    intro i hi y hy
    have hle : (i : ℝ)*h ≤ ((i+1 : ℕ) : ℝ)*h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ i)) hh.le
    have hy' := hsub i hi hy
    have hi' := hsub i hi ⟨le_rfl, hle⟩
    have hdist : dist (x,y) (x,(i : ℝ)*h) < δ := by
      rw [dist_prod_same_left, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1)]
      apply lt_of_le_of_lt _ hhd
      rw [Nat.cast_succ, add_mul, one_mul] at hy
      linarith [hy.2]
    have h := hdisc (x,y) ⟨hx,hy'.1,hy'.2.trans hx.2⟩
      (x,(i : ℝ)*h) ⟨hx,hi'.1,hi'.2.trans hx.2⟩ hdist
    simp only [Real.dist_eq, G, max_eq_right hy'.1, max_eq_right hi'.1,
      max_eq_right (sub_nonneg.mpr hy'.2), max_eq_right (sub_nonneg.mpr hi'.2)] at h
    exact h.le
  refine (LoeffenRenaud2010.Bridges.uniform_grid_left_quadrature_error P h κ N hh.le hInt hosc).trans ?_
  dsimp [κ]
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by linarith : 0 < T+1)).mpr
  calc
    _ ≤ (T+1)*ε := mul_le_mul_of_nonneg_right (hNT.trans (by linarith)) hε.le
    _ = _ := mul_comm _ _
