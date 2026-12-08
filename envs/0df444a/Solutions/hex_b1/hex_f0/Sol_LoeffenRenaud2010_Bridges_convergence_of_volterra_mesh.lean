-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.convergence_of_volterra_mesh
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T07:54:02.294771+00:00
-- url     : https://prove2.me/submissions/2b013a02-8224-41b2-b1e2-022e77928029

import Theorems.hex_93.hex_a2.Thm_LoeffenRenaud2010_Bridges_uniform_volterra_riemann_error
import Theorems.hex_32.hex_d8.Thm_LoeffenRenaud2010_Bridges_discrete_volterra_stability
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

private theorem volterra_mesh_reindex (a b : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.Ico 1 (n+1), a j*b (n+1-j)) =
      ∑ i ∈ Finset.range n, a (n-i)*b (i+1) := by
  let F (i : ℕ) := a (n+1-i)*b i
  have H := Finset.sum_Ico_reflect F 1 (m := n+1) (n := n+1) (by omega)
  rw [show n+1+1-(n+1) = 1 by omega, show n+1+1-1 = n+1 by omega] at H
  calc
    _ = ∑ j ∈ Finset.Ico 1 (n+1), F (n+1-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := (Finset.mem_Ico.mp hj).2
      simp only [F, show n+1-(n+1-j) = j by omega]
    _ = ∑ j ∈ Finset.Ico 1 (n+1), F j := H
    _ = ∑ i ∈ Finset.range n, a (n-i)*b (i+1) := by
      rw [← Finset.sum_Ico_add' F 0 n 1, Nat.Ico_zero_eq_range]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [F, show n+1-(i+1) = n-i by omega]

theorem solution (f z : ℝ → ℝ) (M T ε : ℝ)
    (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (hf : ContinuousOn f (Ici 0)) (hz : ContinuousOn z (Ici 0))
    (hfB : ∀ x ≥ (0 : ℝ), 0 ≤ f x ∧ f x ≤ M)
    (hZ : ∀ x ≥ (0 : ℝ), z x = f x + ∫ y in (0 : ℝ)..x, f y*z (x-y)) :
    ∃ δ > 0, ∀ h : ℝ, 0 < h → h < δ → ∀ v : ℕ → ℝ,
      (∀ j : ℕ, 0 < j → v j = f (j*h) + h *
        ∑ i ∈ Finset.Ico 1 j, f (i*h) * v (j-i)) →
      ∀ j : ℕ, 0 < j → (j : ℝ)*h ≤ T → |v j - z (j*h)| ≤ ε := by
  let η := ε / Real.exp (T*M)
  have hη : 0 < η := div_pos hε (Real.exp_pos _)
  obtain ⟨d,hd,hGrid⟩ := LoeffenRenaud2010.Bridges.uniform_volterra_riemann_error f z hf hz T (η/2) hT (by positivity)
  obtain ⟨B,hB⟩ := (isCompact_Icc (α := ℝ) (a := 0) (b := T)).bddAbove_image
    (hz.norm.mono fun _ hy => hy.1)
  have hB0 : 0 ≤ B := (norm_nonneg (z 0)).trans (hB ⟨0, ⟨le_rfl,hT⟩, rfl⟩)
  let d₂ := (η/2) / (M*B+1)
  have hd₂ : 0 < d₂ := div_pos (by positivity) (by positivity)
  refine ⟨min d d₂, lt_min hd hd₂, ?_⟩
  intro h hh hhd v hv j hj hjT
  have h₁ : h < d := hhd.trans_le (min_le_left _ _)
  have h₂ : h < d₂ := hhd.trans_le (min_le_right _ _)
  let a (n : ℕ) := f ((n+1 : ℕ)*h)
  let V (n : ℕ) := v (n+1)
  let w (n : ℕ) := z ((n+1 : ℕ)*h)
  let k (n i : ℕ) := f ((n-i : ℕ)*h)
  have hkv (n : ℕ) (_hn : n < j) (i : ℕ) (_hi : i < n) :
      0 ≤ k n i ∧ k n i ≤ M := hfB _ (by positivity)
  have hvv (n : ℕ) (_hn : n < j) :
      V n = a n + h * ∑ i ∈ Finset.range n, k n i * V i := by
    have H := hv (n+1) (Nat.succ_pos n)
    rw [volterra_mesh_reindex (fun i => f ((i : ℝ)*h)) v n] at H
    exact H
  have hww (n : ℕ) (hn : n < j) :
      |w n - (a n + h * ∑ i ∈ Finset.range n, k n i * w i)| ≤ η := by
    have hnT : ((n+1 : ℕ) : ℝ)*h ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hn)) hh.le).trans hjT
    have hn0 : 0 ≤ ((n+1 : ℕ) : ℝ)*h := by positivity
    let x := ((n+1 : ℕ) : ℝ)*h
    let P (i : ℕ) := f ((i : ℝ)*h) * z (x-(i : ℝ)*h)
    have hsplit : (∑ i ∈ Finset.range (n+1), P i) = P 0 + ∑ i ∈ Finset.Ico 1 (n+1), P i := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
    have hre : (∑ i ∈ Finset.Ico 1 (n+1), P i) = ∑ i ∈ Finset.range n, k n i*w i := by
      have H := volterra_mesh_reindex (fun i => f ((i : ℝ)*h)) (fun i => z ((i : ℝ)*h)) n
      refine Eq.trans ?_ H
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).2
      simp only [P, x, Nat.cast_sub hi'.le, sub_mul]
    have hW : w n = a n + ∫ y in (0 : ℝ)..x, f y*z (x-y) := hZ x hn0
    have he : |(∫ y in (0 : ℝ)..x, f y*z (x-y)) -
        h * ∑ i ∈ Finset.range (n+1), P i| ≤ η/2 := hGrid h (n+1) hh h₁ hnT
    have he0 : |h * P 0| ≤ η/2 := by
      have hzx : ‖z x‖ ≤ B := hB ⟨x, ⟨hn0,hnT⟩, rfl⟩
      simp only [P, Nat.cast_zero, zero_mul, sub_zero, abs_mul, abs_of_nonneg hh.le,
        abs_of_nonneg (hfB 0 le_rfl).1]
      calc
        _ ≤ h * (M*B+1) := by
          have hh₂ : f 0 * |z x| ≤ M*B := mul_le_mul (hfB 0 le_rfl).2
            (by simpa only [Real.norm_eq_abs] using hzx)
            (abs_nonneg _) hM
          exact mul_le_mul_of_nonneg_left (hh₂.trans (by linarith)) hh.le
        _ ≤ _ := (le_div_iff₀ (by positivity : 0 < M*B+1)).mp h₂.le
    rw [hW, ← hre]
    let E := (∫ y in (0 : ℝ)..x, f y*z (x-y)) - h * ∑ i ∈ Finset.range (n+1), P i
    have hE : a n + (∫ y in (0 : ℝ)..x, f y*z (x-y)) -
        (a n + h * ∑ i ∈ Finset.Ico 1 (n+1), P i) = E + h*P 0 := by
      dsimp [E]
      rw [hsplit]
      ring
    rw [hE]
    exact (abs_add_le _ _).trans (by linarith)
  have hn : j-1 < j := by omega
  have hp := LoeffenRenaud2010.Bridges.discrete_volterra_stability a V w k h M η j hh.le hM hη.le hkv hvv hww (j-1) hn
  have hjid : j-1+1=j := by omega
  simp only [V,w,hjid] at hp
  refine hp.trans ?_
  have hpow : ((j-1 : ℕ) : ℝ)*h*M ≤ T*M := by
    apply mul_le_mul_of_nonneg_right _ hM
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.sub_le j 1)) hh.le).trans hjT
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) hη.le).trans
    (by dsimp [η]; rw [div_mul_cancel₀ _ (Real.exp_pos _).ne'])
