-- Prove2me | solution 1 for DecentralizedDistribution.FirstBest.side_payments_preserve_equilibrium_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:32:56.282621+00:00
-- url     : https://prove2.me/submissions/ab065dfa-6db1-4916-9e5b-e6a0599be3e0

import Mathlib
import Definitions.hex_f2.hex_0f.Def_Supermodularity_Cooperative_Core
import Definitions.hex_23.hex_8c.Def_DecentralizedDistribution_FirstBest_System
import Definitions.hex_ff.hex_b9.Def_DecentralizedDistribution_FirstBest_DualPrices
import Definitions.hex_6c.hex_94.Def_DecentralizedDistribution_FirstBest_Game
import Theorems.hex_ca.hex_bd.Thm_DecentralizedDistribution_FirstBest_dual_allocation_in_core
import Theorems.hex_7e.hex_96.Thm_DecentralizedDistribution_FirstBest_exists_measurable_optimalDual

open MeasureTheory Supermodularity.Cooperative DecentralizedDistribution.FirstBest

namespace DDFBAux

variable {N W : ℕ}

lemma sum_dualAllocation (Z : Profile N W) (D : Demand N) (p : DualPrices N W) :
    ∑ n, dualAllocation Z D p n = dualObjective Z D p := by
  unfold dualAllocation dualObjective
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm]
  congr 2
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.mul_sum]

lemma cv_eq (sys : System N W) (Z : Profile N W) (hZ : Z.Nonneg) (D : Demand N)
    (p : DualPrices N W) (hp : IsOptimalDual sys Z D p) :
    coalitionValue sys Finset.univ Z D = dualObjective Z D p := by
  have h := ((dual_allocation_in_core sys Z hZ D).2.2 p hp).1
  rw [← sum_dualAllocation]
  exact h.symm

lemma cv_le (sys : System N W) (Z : Profile N W) (hZ : Z.Nonneg) (D : Demand N)
    (p : DualPrices N W) (hp : IsDualFeasible sys p) :
    coalitionValue sys Finset.univ Z D ≤ dualObjective Z D p := by
  obtain ⟨p', hp'⟩ := (dual_allocation_in_core sys Z hZ D).2.1
  rw [cv_eq sys Z hZ D p' hp']
  exact hp'.2 p hp

lemma continuous_dualObjective (Z : Profile N W) (p : DualPrices N W) :
    Continuous (fun D : Demand N => dualObjective Z D p) := by
  unfold dualObjective residualInv residualDem
  fun_prop

lemma measurable_cv (sys : System N W) (Z : Profile N W) (hZ : Z.Nonneg) :
    Measurable (fun D : Demand N => coalitionValue sys Finset.univ Z D) := by
  apply measurable_of_Iio
  intro c
  have : (fun D : Demand N => coalitionValue sys Finset.univ Z D) ⁻¹' Set.Iio c =
      ⋃ p ∈ {p : DualPrices N W | IsDualFeasible sys p}, {D | dualObjective Z D p < c} := by
    ext D
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro h
      obtain ⟨p, hp⟩ := (dual_allocation_in_core sys Z hZ D).2.1
      exact ⟨p, hp.1, by rw [← cv_eq sys Z hZ D p hp]; exact h⟩
    · rintro ⟨p, hp, h⟩
      exact lt_of_le_of_lt (cv_le sys Z hZ D p hp) h
  rw [this]
  apply IsOpen.measurableSet
  exact isOpen_biUnion fun p _ => isOpen_lt (continuous_dualObjective Z p) continuous_const

lemma dualAllocation_nonneg (Z : Profile N W) (hZ : Z.Nonneg) (D : Demand N)
    (p : DualPrices N W) (hp1 : ∀ j, 0 ≤ p.1 j) (hp2 : ∀ w, 0 ≤ p.2.1 w) (hp3 : ∀ n, 0 ≤ p.2.2 n)
    (n : Fin N) : 0 ≤ dualAllocation Z D p n := by
  unfold dualAllocation residualInv residualDem
  have h1 := mul_nonneg (hp1 n) (le_max_right ((Z n).X - D n) 0)
  have h3 := mul_nonneg (hp3 n) (le_max_right (D n - (Z n).X) 0)
  have h2 : 0 ≤ ∑ w, p.2.1 w * (Z n).Y w :=
    Finset.sum_nonneg fun w _ => mul_nonneg (hp2 w) ((hZ n).2 w)
  linarith

lemma cv_nonneg (sys : System N W) (Z : Profile N W) (hZ : Z.Nonneg) (D : Demand N) :
    0 ≤ coalitionValue sys Finset.univ Z D := by
  obtain ⟨p, hp⟩ := (dual_allocation_in_core sys Z hZ D).2.1
  rw [cv_eq sys Z hZ D p hp, ← sum_dualAllocation]
  exact Finset.sum_nonneg fun n _ =>
    dualAllocation_nonneg Z hZ D p hp.1.1 hp.1.2.1 hp.1.2.2.1 n

/-- A universal upper bound constant for the margins. -/
noncomputable def M (sys : System N W) : ℝ := ∑ i, ∑ n, |sys.margin i n|

lemma margin_le_M (sys : System N W) (i : Fin N ⊕ Fin W) (n : Fin N) : sys.margin i n ≤ M sys := by
  unfold M
  calc sys.margin i n ≤ |sys.margin i n| := le_abs_self _
    _ ≤ ∑ n', |sys.margin i n'| :=
        Finset.single_le_sum (f := fun n' => |sys.margin i n'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ n)
    _ ≤ ∑ i', ∑ n', |sys.margin i' n'| :=
        Finset.single_le_sum (f := fun i' => ∑ n', |sys.margin i' n'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma M_nonneg (sys : System N W) : 0 ≤ M sys :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma cv_le_bound (sys : System N W) (Z : Profile N W) (hZ : Z.Nonneg) (D : Demand N)
    (hD : ∀ n, 0 ≤ D n) :
    coalitionValue sys Finset.univ Z D ≤
      M sys * ((∑ j, (Z j).X) + ∑ w, ∑ n, (Z n).Y w) := by
  let p : DualPrices N W := (fun _ => M sys, fun _ => M sys, fun _ => 0)
  have hp : IsDualFeasible sys p := by
    refine ⟨fun _ => M_nonneg sys, fun _ => M_nonneg sys, fun _ => le_refl 0, ?_, ?_⟩
    · intro j n
      simp only [p, add_zero]
      exact mul_le_mul_of_nonneg_left (margin_le_M sys _ n) (sys.β_nonneg _ n)
    · intro w n
      simp only [p, add_zero]
      exact mul_le_mul_of_nonneg_left (margin_le_M sys _ n) (sys.β_nonneg _ n)
  refine le_trans (cv_le sys Z hZ D p hp) ?_
  simp only [dualObjective, p, zero_mul, Finset.sum_const_zero, add_zero]
  have hH : ∑ j, residualInv Z D j ≤ ∑ j, (Z j).X :=
    Finset.sum_le_sum fun j _ => max_le (by linarith [hD j]) (hZ j).1
  have hM := M_nonneg sys
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  nlinarith

lemma integrable_bdd {f : Demand N → ℝ} (μ : Measure (Demand N)) [IsFiniteMeasure μ]
    (hf : Measurable f) (a b : ℝ) (h : ∀ᵐ D ∂μ, a ≤ f D ∧ f D ≤ b) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable (max |a| |b|) ?_
  filter_upwards [h] with D hD
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have := neg_abs_le a
    have := le_max_left |a| |b|
    linarith [hD.1]
  · have := le_abs_self b
    have := le_max_right |a| |b|
    linarith [hD.2]

lemma integrable_cv (sys : System N W) (μ : Measure (Demand N)) [IsFiniteMeasure μ]
    (hD : ∀ᵐ D ∂μ, ∀ n, 0 ≤ D n) (Z : Profile N W) (hZ : Z.Nonneg) :
    Integrable (fun D => coalitionValue sys Finset.univ Z D) μ := by
  refine integrable_bdd μ (measurable_cv sys Z hZ) 0
    (M sys * ((∑ j, (Z j).X) + ∑ w, ∑ n, (Z n).Y w)) ?_
  filter_upwards [hD] with D hD
  exact ⟨cv_nonneg sys Z hZ D, cv_le_bound sys Z hZ D hD⟩

lemma integrable_sales (μ : Measure (Demand N)) [IsFiniteMeasure μ]
    (hD : ∀ᵐ D ∂μ, ∀ n, 0 ≤ D n) (Z : Profile N W) (hZ : Z.Nonneg) (n : Fin N) :
    Integrable (fun D => sales Z D n) μ := by
  refine integrable_bdd μ (by unfold sales; fun_prop) 0 (Z n).X ?_
  filter_upwards [hD] with D hD
  unfold sales
  exact ⟨le_min (hZ n).1 (hD n), min_le_left _ _⟩

lemma integrable_resInv (μ : Measure (Demand N)) [IsFiniteMeasure μ]
    (hD : ∀ᵐ D ∂μ, ∀ n, 0 ≤ D n) (Z : Profile N W) (hZ : Z.Nonneg) (n : Fin N) :
    Integrable (fun D => residualInv Z D n) μ := by
  refine integrable_bdd μ (by unfold residualInv; fun_prop) 0 (Z n).X ?_
  filter_upwards [hD] with D hD
  unfold residualInv
  exact ⟨le_max_right _ _, max_le (by linarith [hD n]) (hZ n).1⟩

lemma integrable_localProfit (sys : System N W) (μ : Measure (Demand N)) [IsFiniteMeasure μ]
    (hD : ∀ᵐ D ∂μ, ∀ n, 0 ≤ D n) (Z : Profile N W) (hZ : Z.Nonneg) (n : Fin N) :
    Integrable (fun D => localProfit sys Z D n) μ := by
  unfold localProfit
  exact ((((integrable_sales μ hD Z hZ n).const_mul _).add
    ((integrable_resInv μ hD Z hZ n).const_mul _)).sub (integrable_const _)).sub
    (integrable_const _)

lemma integrable_centralProfit (sys : System N W) (μ : Measure (Demand N)) [IsFiniteMeasure μ]
    (hD : ∀ᵐ D ∂μ, ∀ n, 0 ≤ D n) (Z : Profile N W) (hZ : Z.Nonneg) :
    Integrable (fun D => centralProfit sys Z D) μ := by
  unfold centralProfit
  refine Integrable.add (Integrable.sub ?_ (integrable_const _)) (integrable_cv sys μ hD Z hZ)
  refine integrable_finsetSum _ fun n _ => ?_
  exact (((integrable_sales μ hD Z hZ n).const_mul _).add
    ((integrable_resInv μ hD Z hZ n).const_mul _)).sub (integrable_const _)

lemma update_nonneg (Z : Profile N W) (hZ : Z.Nonneg) (n : Fin N) (z : Position W)
    (hz : z.Nonneg) : Profile.Nonneg (Function.update Z n z) := by
  intro m
  by_cases h : m = n
  · subst h; simpa using hz
  · simpa [Function.update_of_ne h] using hZ m

end DDFBAux

open DDFBAux

theorem solution {N W : ℕ} (sys : System N W)
    (μ : Measure (Demand N)) [IsProbabilityMeasure μ]
    (hD : ∀ᵐ D ∂μ, ∀ n, 0 ≤ D n)
    (α : AllocationRule N W)
    (hα : ∀ Z : Profile N W, Z.Nonneg → ∀ n, Integrable (fun D => payoff sys α Z D n) μ)
    (Zm : Profile N W) (hZm : IsNashEquilibrium sys μ α Zm) :
    ∃ w : Fin N → Demand N → ℝ, (∀ n, Integrable (w n) μ) ∧
      (∀ Z : Profile N W,
        IsNashEquilibrium sys μ (fun Z' D n => α Z' D n + w n D) Z ↔ IsNashEquilibrium sys μ α Z) ∧
      ∀ D : Demand N,
        (fun n => α Zm D n + w n D) ∈ Core Finset.univ (fun S => coalitionValue sys S Zm D) := by
  have hZ := hZm.1
  obtain ⟨sel, hsel_meas, hsel_opt⟩ := exists_measurable_optimalDual sys Zm hZ
  -- integrability of the dual allocation
  have hda : ∀ n, Integrable (fun D => dualAllocation Zm D (sel D) n) μ := by
    intro n
    have hm : Measurable (fun D => dualAllocation Zm D (sel D) n) := by
      unfold dualAllocation residualInv residualDem
      fun_prop
    refine integrable_bdd μ hm 0 (M sys * ((∑ j, (Zm j).X) + ∑ w, ∑ n, (Zm n).Y w)) ?_
    filter_upwards [hD] with D hD
    have hp := hsel_opt D
    have hnn := dualAllocation_nonneg Zm hZ D (sel D) hp.1.1 hp.1.2.1 hp.1.2.2.1
    refine ⟨hnn n, ?_⟩
    refine le_trans ?_ (cv_le_bound sys Zm hZ D hD)
    rw [cv_eq sys Zm hZ D (sel D) hp, ← sum_dualAllocation]
    exact Finset.single_le_sum (f := fun m => dualAllocation Zm D (sel D) m)
      (fun m _ => hnn m) (Finset.mem_univ n)
  let w : Fin N → Demand N → ℝ := fun n D => dualAllocation Zm D (sel D) n - α Zm D n
  have hαZm : ∀ n, Integrable (fun D => α Zm D n) μ := by
    intro n
    have h := (hα Zm hZ n).sub (integrable_localProfit sys μ hD Zm hZ n)
    refine h.congr (Filter.Eventually.of_forall fun D => ?_)
    simp only [payoff, Pi.sub_apply]
    ring
  have hw : ∀ n, Integrable (w n) μ := fun n => (hda n).sub (hαZm n)
  have hpay : ∀ Z : Profile N W, Z.Nonneg → ∀ n,
      expectedPayoff sys μ (fun Z' D n => α Z' D n + w n D) Z n =
        expectedPayoff sys μ α Z n + ∫ D, w n D ∂μ := by
    intro Z hZ' n
    unfold expectedPayoff
    rw [← integral_add (hα Z hZ' n) (hw n)]
    congr 1
    funext D
    simp only [payoff]
    ring
  refine ⟨w, hw, ?_, ?_⟩
  · intro Z
    constructor
    · rintro ⟨hZ', h⟩
      refine ⟨hZ', fun n z hz => ?_⟩
      have := h n z hz
      rw [hpay _ (update_nonneg Z hZ' n z hz), hpay _ hZ'] at this
      linarith
    · rintro ⟨hZ', h⟩
      refine ⟨hZ', fun n z hz => ?_⟩
      have := h n z hz
      rw [hpay _ (update_nonneg Z hZ' n z hz), hpay _ hZ']
      linarith
  · intro D
    have hcore := (dual_allocation_in_core sys Zm hZ D).2.2 (sel D) (hsel_opt D)
    have : (fun n => α Zm D n + w n D) = dualAllocation Zm D (sel D) := by
      funext n
      simp only [w]
      ring
    rw [this]
    exact hcore
