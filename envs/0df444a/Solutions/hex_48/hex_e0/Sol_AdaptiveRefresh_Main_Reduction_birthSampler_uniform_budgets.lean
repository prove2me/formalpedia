-- Prove2me | solution 1 for AdaptiveRefresh.Main.Reduction.birthSampler_uniform_budgets
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-12T23:44:08.982674+00:00
-- url     : https://prove2.me/submissions/a9e2b50e-d7ae-41eb-b6c5-ab220aa30327

import Definitions.hex_92.hex_dd.Def_AdaptiveRefresh_Main_ExpanderCapacityBits
import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
set_option autoImplicit false
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction AdaptiveRefresh.Main.RAMImplementation

theorem capacityBits_le_real_log (m : ℕ) :
    (capacityBits (max 2 m) : ℝ) ≤ 1 + Real.log (max 2 m : ℕ) / Real.log 2 := by
  let M := max 2 m
  have hM : M ≠ 0 := by dsimp [M]; omega
  have hPow : (2 : ℝ) ^ M.log2 ≤ (M : ℝ) := by
    exact_mod_cast Nat.log2_self_le hM
  have hLow := Real.log_le_log (show 0 < (2 : ℝ) ^ M.log2 by positivity) hPow
  rw [Real.log_pow] at hLow
  have hLog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := (le_div_iff₀ hLog).mpr hLow
  change (capacityBits M : ℝ) ≤ 1 + Real.log (M : ℝ) / Real.log 2
  simp only [capacityBits, if_neg hM, Nat.cast_add, Nat.cast_one]
  linarith

theorem solution (K d : ℕ) (c : ℝ) :
    ∃ Csize Cwork : ℝ, 0 < Csize ∧ 0 < Cwork ∧
      ∀ n globalM birthM j : ℕ, max 2 birthM ≤ (max 2 globalM)^d →
        ∀ η : ℝ, 0 < η →
        let b := capacityBits (max 2 globalM)
        let B := sampledTransferBounds (K*b^2) ((b : ℝ)*c)
        sizeBudget B n birthM η ≤ Csize*n*logCapacity globalM^4*η⁻¹^2 ∧
        initBudget B n birthM η ≤ Cwork*(n+birthM+1)*logCapacity globalM^8*η⁻¹^4 ∧
        updateBudget B birthM j η ≤ Cwork*(j+1)*logCapacity globalM^8*η⁻¹^4 := by
  let r : ℝ := 1+(Real.log 2)⁻¹
  let u : ℝ := d+1
  let Csize := (10^4 : ℝ)*4*(K+1)*r^2*u^2
  let Cwork := (10^12 : ℝ)*(K*r^2+(⌈c⌉₊ : ℝ)*r+10)*u^6
  have hr : 0 < r := by dsimp [r]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨Csize,Cwork,by dsimp [Csize]; positivity,by dsimp [Cwork]; positivity,?_⟩
  intro n globalM birthM j cap η hη
  let M : ℝ := (max 2 globalM : ℕ)
  let l := logCapacity globalM
  let b := capacityBits (max 2 globalM)
  have hM : 1 ≤ M := by
    change 1 ≤ ((max 2 globalM : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ max 2 globalM by omega)
  have nonnegLog : 0 ≤ Real.log M := Real.log_nonneg hM
  have hl : 1 ≤ l := by unfold l logCapacity; linarith
  have hlocal : 0 ≤ logCapacity birthM := by
    unfold logCapacity
    have h : 1 ≤ ((max 2 birthM : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ max 2 birthM by omega)
    linarith [Real.log_nonneg h]
  have hcap : ((max 2 birthM : ℕ) : ℝ) ≤ M^d := by
    change ((max 2 birthM : ℕ) : ℝ) ≤ ((max 2 globalM : ℕ) : ℝ)^d
    exact_mod_cast cap
  have localLog : logCapacity birthM ≤ u*l := by
    have h := Real.log_le_log (by positivity : 0 < ((max 2 birthM : ℕ) : ℝ)) hcap
    rw [Real.log_pow] at h
    dsimp [u,l,logCapacity,M] at h nonnegLog ⊢
    nlinarith
  have bitEstimate : (b : ℝ) ≤ r*l := by
    have h := capacityBits_le_real_log globalM
    have nonneg : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
    dsimp [b,r,l,logCapacity]
    rw [div_eq_mul_inv] at h
    nlinarith
  have hceil : (⌈(b : ℝ)*c⌉₊ : ℝ) ≤ (b : ℝ)*(⌈c⌉₊ : ℝ) := by
    exact_mod_cast (Nat.ceil_le.mpr (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)))
  have coefficient : (K : ℝ)*b^2 + (⌈(b : ℝ)*c⌉₊ : ℝ)+10 ≤
      (K*r^2+(⌈c⌉₊ : ℝ)*r+10)*l^2 := by
    have b2 : (b : ℝ)^2 ≤ (r*l)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) bitEstimate _
    have sq : l ≤ l^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ l)]
    have one : 1 ≤ l^2 := hl.trans sq
    calc
      _ ≤ K*(r*l)^2 + (⌈c⌉₊ : ℝ)*(r*l) + 10 := by
        have := mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg (α := ℝ) K)
        have := hceil.trans (mul_le_mul_of_nonneg_right bitEstimate (Nat.cast_nonneg (α := ℝ) ⌈c⌉₊))
        linarith
      _ ≤ K*(r*l)^2 + (⌈c⌉₊ : ℝ)*r*l^2 + 10*l^2 := by
        have middle : (⌈c⌉₊ : ℝ)*(r*l) ≤ (⌈c⌉₊ : ℝ)*r*l^2 := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left sq
            (mul_nonneg (Nat.cast_nonneg (α := ℝ) ⌈c⌉₊) hr.le)
        exact add_le_add (add_le_add le_rfl middle) (by simpa using mul_le_mul_of_nonneg_left one (by norm_num : (0 : ℝ) ≤ 10))
      _ = _ := by ring
  dsimp only
  change _ ≤ Csize*n*l^4*η⁻¹^2 ∧
    _ ≤ Cwork*(n+birthM+1)*l^8*η⁻¹^4 ∧ _ ≤ Cwork*(j+1)*l^8*η⁻¹^4
  unfold initBudget updateBudget sizeBudget sampledTransferBounds
  push_cast
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ (10^4 : ℝ)*(4*((K+1)*(r*l)^2))*n*(u*l)^2*η⁻¹^2 := by
        gcongr <;> linarith
      _ = _ := by dsimp [Csize]; ring
  · calc
      _ ≤ (10^12 : ℝ)*((K*r^2+(⌈c⌉₊ : ℝ)*r+10)*l^2)*(n+birthM+1)*(u*l)^6*η⁻¹^4 := by gcongr
      _ = _ := by dsimp [Cwork]; ring
  · calc
      _ ≤ (10^12 : ℝ)*((K*r^2+(⌈c⌉₊ : ℝ)*r+10)*l^2)*(j+1)*(u*l)^6*η⁻¹^4 := by gcongr
      _ = _ := by dsimp [Cwork]; ring
