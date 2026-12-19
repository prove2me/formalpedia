-- Prove2me | solution 1 for KellyLossNetworks.Primal.primal_unique
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-19T05:09:48.928589+00:00
-- url     : https://prove2.me/submissions/10523587-4134-41d8-aac2-43742df044fa

import Mathlib
import Definitions.hex_86.hex_29.Def_KellyLossNetworks_Primal_Problem

open KellyLossNetworks.Primal

private theorem bound_aux (ν t : ℝ) (hν : 0 < ν) (ht : 0 ≤ t) :
    t * Real.log ν - t * Real.log t + t ≤ Real.exp 1 * ν - t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp; positivity
  · have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos (Real.exp_pos 1) hν) ht)
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hν).ne' ht.ne',
      Real.log_mul (Real.exp_pos 1).ne' hν.ne', Real.log_exp] at h
    have h2 := mul_le_mul_of_nonneg_left h ht.le
    have e : t * (Real.exp 1 * ν / t - 1) = Real.exp 1 * ν - t := by
      field_simp
    nlinarith

theorem solution {J R : ℕ} (A : Fin J → Fin R → ℕ)
    (ν : Fin R → ℝ) (C : Fin J → ℕ) (hν : ∀ r, 0 < ν r) :
    ∃! x : Fin R → ℝ,
      x ∈ primalFeasible A C ∧
      IsMaxOn (primalObjective ν) (primalFeasible A C) x := by
  have hFcont : Continuous (primalObjective ν) := by
    unfold primalObjective
    apply continuous_finsetSum
    intro r _
    have h1 : Continuous (fun x : Fin R → ℝ => x r * Real.log (ν r)) :=
      (continuous_apply r).mul continuous_const
    have h2 : Continuous (fun x : Fin R → ℝ => x r * Real.log (x r)) :=
      Real.continuous_mul_log.comp (continuous_apply r)
    exact (h1.sub h2).add (continuous_apply r)
  have hF0 : primalObjective ν 0 = 0 := by simp [primalObjective]
  have hFle : ∀ x ∈ primalFeasible A C, primalObjective ν x ≤
      Real.exp 1 * ∑ r, ν r - ∑ r, x r := by
    intro x hx
    unfold primalObjective
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun r _ => bound_aux (ν r) (x r) (hν r) (hx.1 r))
  have hconv : Convex ℝ (primalFeasible A C) := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun r => ?_, fun j => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ha (hx.1 r)) (mul_nonneg hb (hy.1 r))
    · have e : ∑ r, (A j r : ℝ) * (a • x + b • y) r =
          a * ∑ r, (A j r : ℝ) * x r + b * ∑ r, (A j r : ℝ) * y r := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
      rw [e]
      have h1 := hx.2 j
      have h2 := hy.2 j
      nlinarith
  set M : ℝ := Real.exp 1 * ∑ r, ν r with hM
  have hMnn : 0 ≤ M := by
    have : 0 ≤ ∑ r, ν r := Finset.sum_nonneg (fun r _ => (hν r).le)
    positivity
  let K : Set (Fin R → ℝ) := primalFeasible A C ∩ {x | ∑ r, x r ≤ M}
  have hKc : IsCompact K := by
    apply (isCompact_Icc (a := (0 : Fin R → ℝ)) (b := fun _ => M)).of_isClosed_subset
    · have hc1 : IsClosed {z : Fin R → ℝ | ∀ r, 0 ≤ z r} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter (fun r => isClosed_le continuous_const (continuous_apply r))
      have hc3 : IsClosed {z : Fin R → ℝ | ∀ j, ∑ r, (A j r : ℝ) * z r ≤ (C j : ℝ)} := by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter (fun j => isClosed_le
          (continuous_finsetSum _ (fun r _ => continuous_const.mul (continuous_apply r)))
          continuous_const)
      have hc2 : IsClosed {z : Fin R → ℝ | ∑ r, z r ≤ M} :=
        isClosed_le (continuous_finsetSum _ (fun j _ => continuous_apply j)) continuous_const
      exact (hc1.inter hc3).inter hc2
    · intro z hz
      refine ⟨fun r => hz.1.1 r, fun r => ?_⟩
      have : z r ≤ ∑ i, z i := Finset.single_le_sum (fun i _ => hz.1.1 i) (Finset.mem_univ r)
      exact le_trans this hz.2
  have h0K : (0 : Fin R → ℝ) ∈ K := by
    refine ⟨⟨fun r => le_refl _, fun j => ?_⟩, ?_⟩
    · simp
    · simpa using hMnn
  obtain ⟨x0, hx0K, hx0⟩ := hKc.exists_isMaxOn ⟨0, h0K⟩ hFcont.continuousOn
  have hmax : ∀ z ∈ primalFeasible A C, primalObjective ν z ≤ primalObjective ν x0 := by
    intro z hz
    by_cases hzM : ∑ r, z r ≤ M
    · exact hx0 ⟨hz, hzM⟩
    · push Not at hzM
      have h1 := hFle z hz
      have h2 : primalObjective ν 0 ≤ primalObjective ν x0 := hx0 h0K
      linarith
  refine ⟨x0, ⟨hx0K.1, fun z hz => hmax z hz⟩, ?_⟩
  rintro y ⟨hyf, hymax⟩
  have hymax' : ∀ z ∈ primalFeasible A C, primalObjective ν z ≤ primalObjective ν y :=
    fun z hz => hymax hz
  by_contra hne
  have hxy : primalObjective ν x0 = primalObjective ν y :=
    le_antisymm (hymax' x0 hx0K.1) (hmax y hyf)
  -- strict concavity of the objective
  have hmid : ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) ∈ primalFeasible A C :=
    hconv hyf hx0K.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨r0, hr0⟩ : ∃ r, y r ≠ x0 r := by
    by_contra h
    push Not at h
    exact hne (funext (fun r => h r))
  have hle : ∀ r : Fin R, ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r *
        Real.log (((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r) ≤
      (1/2) * (y r * Real.log (y r)) + (1/2) * (x0 r * Real.log (x0 r)) := by
    intro r
    have h := Real.convexOn_mul_log.2 (show y r ∈ Set.Ici (0:ℝ) from hyf.1 r)
      (show x0 r ∈ Set.Ici (0:ℝ) from hx0K.1.1 r) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa [smul_eq_mul] using h
  have hlt : ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r0 *
        Real.log (((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r0) <
      (1/2) * (y r0 * Real.log (y r0)) + (1/2) * (x0 r0 * Real.log (x0 r0)) := by
    have h := Real.strictConvexOn_mul_log.2 (show y r0 ∈ Set.Ici (0:ℝ) from hyf.1 r0)
      (show x0 r0 ∈ Set.Ici (0:ℝ) from hx0K.1.1 r0) hr0 (by norm_num : (0:ℝ) < 1/2)
      (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    simpa [smul_eq_mul] using h
  have hsum : ∑ r, ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r *
        Real.log (((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r) <
      ∑ r, ((1/2) * (y r * Real.log (y r)) + (1/2) * (x0 r * Real.log (x0 r))) :=
    Finset.sum_lt_sum (fun r _ => hle r) ⟨r0, Finset.mem_univ _, hlt⟩
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hFmid := hymax' _ hmid
  have e : primalObjective ν ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) =
      ∑ r, (((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r * Real.log (ν r)) -
      ∑ r, ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r *
        Real.log (((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r) +
      ∑ r, ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r := by
    unfold primalObjective
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ey : primalObjective ν y = ∑ r, (y r * Real.log (ν r)) - ∑ r, y r * Real.log (y r) +
      ∑ r, y r := by
    unfold primalObjective
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ex : primalObjective ν x0 = ∑ r, (x0 r * Real.log (ν r)) - ∑ r, x0 r * Real.log (x0 r) +
      ∑ r, x0 r := by
    unfold primalObjective
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have l1 : ∑ r, (((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r * Real.log (ν r)) =
      (1/2) * ∑ r, (y r * Real.log (ν r)) + (1/2) * ∑ r, (x0 r * Real.log (ν r)) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have l2 : ∑ r, ((1/2 : ℝ) • y + (1/2 : ℝ) • x0) r =
      (1/2) * ∑ r, y r + (1/2) * ∑ r, x0 r := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
  rw [e, l1, l2] at hFmid
  linarith
