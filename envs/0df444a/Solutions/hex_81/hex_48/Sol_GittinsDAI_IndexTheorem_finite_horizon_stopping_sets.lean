-- Prove2me | solution 1 for GittinsDAI.IndexTheorem.finite_horizon_stopping_sets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:38:42.700787+00:00
-- url     : https://prove2.me/submissions/175dd2d4-b1b0-4ec2-8c5d-f3504cd0668b

import Definitions.hex_2a.hex_82.Def_GittinsChargeInterleaving
import Definitions.hex_db.hex_de.Def_GittinsFiniteRetirementValue
import Definitions.hex_a0.hex_b2.Def_GittinsIndex
import Definitions.hex_5a.hex_82.Def_MarkovChainKernel
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Kernel.Composition.Prod
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.Bounded
import Theorems.hex_05.hex_15.Thm_BanditAlgorithm_gittinsFiniteRetirementValue_mono_of_integrable
import Theorems.hex_e1.hex_a5.Thm_BanditAlgorithm_gittinsRetirementValue_bellman_of_finite_tendsto
import Theorems.hex_c7.hex_fb.Thm_BanditAlgorithm_gittinsRetirementValue_eq_zero_iff_index_le
import Theorems.hex_48.hex_fc.Thm_BanditAlgorithm_gittinsRetirementValue_pos_of_lt_index
import Definitions.hex_1e.hex_fc.Def_AllocationIndices_Index
import Theorems.hex_59.hex_80.Thm_BanditAlgorithm_gittinsRetirementValue_lipschitz_charge
import Theorems.hex_90.hex_d7.Thm_BanditAlgorithm_gittins_stopping_ratio_le_index
import Theorems.hex_44.hex_0a.Thm_BanditAlgorithm_integrable_discountedStoppedSum
import Theorems.hex_13.hex_83.Thm_BanditAlgorithm_integral_discountedStoppedSum_one_bounds
import Theorems.hex_18.hex_2d.Thm_BanditAlgorithm_integral_discountedStoppedSum_sub_charge
import Theorems.hex_1a.hex_c8.Thm_BanditAlgorithm_measurable_gittinsFiniteRetirementValue
import Theorems.hex_7b.hex_22.Thm_BanditAlgorithm_measurable_gittinsRetirementValue_of_finite_tendsto
import Definitions.hex_e9.hex_48.Def_GittinsTerminalPotential
import Definitions.hex_96.hex_e4.Def_GittinsPrevailingChargeValue
import Definitions.hex_33.hex_f2.Def_GittinsDAI_IndexTheorem_FiniteHorizon

open MeasureTheory ProbabilityTheory
open Filter Topology

namespace BanditAlgorithm

noncomputable def finiteRetirementTime
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ) :
    ℕ → ℕ → (ℕ → S) → ℕ
  | _, 0, _ => 0
  | b, n + 1, ω =>
      if 0 ≤ r (ω b) - γ +
          α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P (ω b)
      then 1 + finiteRetirementTime P r α γ (b + 1) n ω
      else 0

noncomputable def finiteRetirementSegment
    {S : Type*} (α : ℝ) (q : S → ℝ)
    (b m : ℕ) (ω : ℕ → S) : ℝ :=
  ∑ j ∈ Finset.range m, α ^ j * q (ω (b + j))

lemma finiteRetirementSegment_succ
    {S : Type*} (α : ℝ) (q : S → ℝ)
    (b m : ℕ) (ω : ℕ → S) :
    finiteRetirementSegment α q b (m + 1) ω =
      q (ω b) + α * finiteRetirementSegment α q (b + 1) m ω := by
  rw [finiteRetirementSegment, finiteRetirementSegment]
  simp only [Finset.sum_range_succ']
  simp only [pow_zero, one_mul]
  have htail :
      (∑ k ∈ Finset.range m,
        α ^ (k + 1) * q (ω (b + (k + 1)))) =
        α * ∑ j ∈ Finset.range m, α ^ j * q (ω (b + 1 + j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [pow_succ]
    ring_nf
  rw [htail]
  simp [add_comm]

lemma measurable_finiteRetirementTime
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) {r : S → ℝ} (hr : Measurable r)
    (α γ : ℝ) :
    ∀ b n, Measurable (finiteRetirementTime P r α γ b n) := by
  intro b n
  induction n generalizing b with
  | zero =>
      simp [finiteRetirementTime]
  | succ n ih =>
      have hv :=
        measurable_gittinsFiniteRetirementValue P hr α γ n
      have hcont : Measurable (fun x ↦
          r x - γ +
            α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P x) := by
        exact (hr.sub measurable_const).add
          (measurable_const.mul
            hv.stronglyMeasurable.integral_kernel.measurable)
      rw [show finiteRetirementTime P r α γ b (n + 1) =
          fun ω ↦
            if 0 ≤ r (ω b) - γ +
                α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P (ω b)
            then 1 + finiteRetirementTime P r α γ (b + 1) n ω
            else 0 by rfl]
      apply Measurable.ite
      · exact measurableSet_le measurable_const
          (hcont.comp (measurable_pi_apply b))
      · fun_prop
      · exact measurable_const

private lemma measurable_trajectory_eval_le
    {S : Type*} [MeasurableSpace S] {b N : ℕ} (hbN : b ≤ N) :
    Measurable[trajectoryFiltration S N] (fun ω : ℕ → S ↦ ω b) := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) :=
    Filtration.piLE (X := fun _ : ℕ ↦ S)
  have hadapt :
      Adapted ℱ (fun t (ω : ℕ → S) ↦ ω t) := by
    intro t
    dsimp [ℱ]
    rw [Filtration.piLE_eq_comap_frestrictLe]
    change Measurable[MeasurableSpace.comap
      (fun (ω : ℕ → S) (i : Finset.Iic t) ↦ ω i.1) inferInstance]
        ((fun z : (i : Finset.Iic t) → S ↦
            z ⟨t, Finset.mem_Iic.2 le_rfl⟩) ∘
          (fun (ω : ℕ → S) (i : Finset.Iic t) ↦ ω i.1))
    exact (measurable_pi_apply _).comp (comap_measurable _)
  have hmeas : Measurable[ℱ N] (fun ω : ℕ → S ↦ ω b) :=
    hadapt.measurable_le hbN
  have hfil : ℱ N = trajectoryFiltration S N := by
    dsimp [ℱ, trajectoryFiltration]
    rw [Filtration.piLE_eq_comap_frestrictLe]
    rfl
  rwa [hfil] at hmeas

lemma measurableSet_finiteRetirementTime_le
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) {r : S → ℝ} (hr : Measurable r)
    (α γ : ℝ) :
    ∀ b n m,
      MeasurableSet[trajectoryFiltration S (b + m)]
        {ω | finiteRetirementTime P r α γ b n ω ≤ m} := by
  intro b n
  induction n generalizing b with
  | zero =>
      intro m
      convert MeasurableSet.univ
      ext ω
      simp [finiteRetirementTime]
  | succ n ih =>
      intro m
      let c : S → ℝ := fun x ↦
        r x - γ +
          α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P x
      have hc : Measurable c := by
        exact (hr.sub measurable_const).add
          (measurable_const.mul
            ((measurable_gittinsFiniteRetirementValue P hr α γ n).stronglyMeasurable
              |>.integral_kernel.measurable))
      cases m with
      | zero =>
          have heval :
              Measurable[trajectoryFiltration S (b + 0)]
                (fun ω : ℕ → S ↦ c (ω b)) :=
            hc.comp (measurable_trajectory_eval_le (by omega))
          have hpos :
              MeasurableSet[trajectoryFiltration S (b + 0)]
                {ω : ℕ → S | 0 ≤ c (ω b)} :=
            measurableSet_le measurable_const heval
          convert hpos.compl using 1
          ext ω
          simp [finiteRetirementTime, c]
      | succ m =>
          have heval :
              Measurable[trajectoryFiltration S (b + (m + 1))]
                (fun ω : ℕ → S ↦ c (ω b)) :=
            hc.comp (measurable_trajectory_eval_le (by omega))
          have hpos :
              MeasurableSet[trajectoryFiltration S (b + (m + 1))]
                {ω : ℕ → S | 0 ≤ c (ω b)} :=
            measurableSet_le measurable_const heval
          have hrec :
              MeasurableSet[trajectoryFiltration S (b + (m + 1))]
                {ω |
                  finiteRetirementTime P r α γ (b + 1) n ω ≤ m} := by
            have heq : b + 1 + m = b + (m + 1) := by omega
            rw [← heq]
            exact ih (b + 1) m
          have hset :
              {ω | finiteRetirementTime P r α γ b (n + 1) ω ≤ m + 1} =
                {ω : ℕ → S | 0 ≤ c (ω b)}ᶜ ∪
                  ({ω : ℕ → S | 0 ≤ c (ω b)} ∩
                    {ω |
                      finiteRetirementTime P r α γ (b + 1) n ω ≤ m}) := by
            ext ω
            simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_compl_iff,
              Set.mem_inter_iff]
            rw [show finiteRetirementTime P r α γ b (n + 1) ω =
                if 0 ≤ c (ω b) then
                  1 + finiteRetirementTime P r α γ (b + 1) n ω
                else 0 by rfl]
            by_cases hp : 0 ≤ c (ω b)
            · simp [hp]
              omega
            · simp [hp]
          rw [hset]
          exact hpos.compl.union (hpos.inter hrec)

lemma finiteRetirementTime_le
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ) :
    ∀ b n ω, finiteRetirementTime P r α γ b n ω ≤ n := by
  intro b n
  induction n generalizing b with
  | zero =>
      intro ω
      simp [finiteRetirementTime]
  | succ n ih =>
      intro ω
      rw [show finiteRetirementTime P r α γ b (n + 1) ω =
          if 0 ≤ r (ω b) - γ +
              α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P (ω b)
          then 1 + finiteRetirementTime P r α γ (b + 1) n ω
          else 0 by rfl]
      split_ifs
      · simpa [Nat.add_comm] using
          Nat.add_le_add_left (ih (b + 1) ω) 1
      · exact Nat.zero_le _

lemma finiteRetirementSegment_time_succ
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    (b n : ℕ) (ω : ℕ → S) :
    finiteRetirementSegment α (fun x ↦ r x - γ) b
        (finiteRetirementTime P r α γ b (n + 1) ω) ω =
      if 0 ≤ r (ω b) - γ +
          α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P (ω b)
      then
        r (ω b) - γ +
          α * finiteRetirementSegment α (fun x ↦ r x - γ) (b + 1)
            (finiteRetirementTime P r α γ (b + 1) n ω) ω
      else 0 := by
  rw [show finiteRetirementTime P r α γ b (n + 1) ω =
      if 0 ≤ r (ω b) - γ +
          α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P (ω b)
      then 1 + finiteRetirementTime P r α γ (b + 1) n ω
      else 0 by rfl]
  split_ifs with h
  · rw [show 1 + finiteRetirementTime P r α γ (b + 1) n ω =
        finiteRetirementTime P r α γ (b + 1) n ω + 1 by omega]
    rw [finiteRetirementSegment_succ]
  · simp [finiteRetirementSegment]

private lemma updateFinset_apply_of_lt
    {S : Type*} (ω : ℕ → S) {b i : ℕ} (hbi : b < i)
    (x₀ : (j : Finset.Iic b) → S) :
    Function.updateFinset ω (Finset.Iic b) x₀ i = ω i := by
  unfold Function.updateFinset
  split_ifs with hi
  · have hib : i ≤ b := Finset.mem_Iic.mp hi
    omega
  · rfl

private lemma finiteRetirementTime_updateFinset_before
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    (ω : ℕ → S) {b c n : ℕ} (hbc : b < c)
    (x₀ : (j : Finset.Iic b) → S) :
    finiteRetirementTime P r α γ c n
        (Function.updateFinset ω (Finset.Iic b) x₀) =
      finiteRetirementTime P r α γ c n ω := by
  induction n generalizing c with
  | zero =>
      simp [finiteRetirementTime]
  | succ n ih =>
      rw [show finiteRetirementTime P r α γ c (n + 1)
            (Function.updateFinset ω (Finset.Iic b) x₀) =
          if 0 ≤ r ((Function.updateFinset ω (Finset.Iic b) x₀) c) - γ +
              α * ∫ y, gittinsFiniteRetirementValue P r α γ n y
                ∂P ((Function.updateFinset ω (Finset.Iic b) x₀) c)
          then 1 + finiteRetirementTime P r α γ (c + 1) n
            (Function.updateFinset ω (Finset.Iic b) x₀)
          else 0 by rfl]
      rw [show finiteRetirementTime P r α γ c (n + 1) ω =
          if 0 ≤ r (ω c) - γ +
              α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P (ω c)
          then 1 + finiteRetirementTime P r α γ (c + 1) n ω
          else 0 by rfl]
      rw [updateFinset_apply_of_lt ω hbc x₀]
      by_cases hc : 0 ≤ r (ω c) - γ +
          α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P (ω c)
      · rw [if_pos hc, if_pos hc]
        exact congrArg (fun z ↦ 1 + z)
          (ih (c := c + 1) (by omega))
      · rw [if_neg hc, if_neg hc]

private lemma finiteRetirementSegment_updateFinset_before
    {S : Type*} (α : ℝ) (q : S → ℝ)
    (ω : ℕ → S) {b c m : ℕ} (hbc : b < c)
    (x₀ : (j : Finset.Iic b) → S) :
    finiteRetirementSegment α q c m
        (Function.updateFinset ω (Finset.Iic b) x₀) =
      finiteRetirementSegment α q c m ω := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [updateFinset_apply_of_lt]
  omega

private lemma integral_partialTraj_succ_current
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (f : S → ℝ) (hf : StronglyMeasurable f)
    (b : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    (∫ (x : (j : Finset.Iic (b + 1)) → S),
        f (x ⟨b + 1, Finset.mem_Iic.2 le_rfl⟩)
        ∂Kernel.partialTraj (X := fun _ : ℕ ↦ S)
          (markovChainStep P) b (b + 1) x₀) =
      ∫ y, f y ∂P (x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩) := by
  let e : ((j : Finset.Iic (b + 1)) → S) → S :=
    fun x ↦ x ⟨b + 1, Finset.mem_Iic.2 le_rfl⟩
  have hmapK :=
    Kernel.map_partialTraj_succ_self
      (X := fun _ : ℕ ↦ S) (κ := markovChainStep P) b
  have hmap :=
    congrArg
      (fun K : Kernel ((j : Finset.Iic b) → S) S ↦ K x₀)
      hmapK
  try dsimp only at hmap
  rw [Kernel.map_apply _ (by fun_prop)] at hmap
  rw [← MeasureTheory.integral_map_of_stronglyMeasurable
    (by fun_prop : Measurable e) hf]
  rw [hmap]
  rfl

noncomputable def finiteRetirementPayoff
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    (b n : ℕ) (ω : ℕ → S) : ℝ :=
  finiteRetirementSegment α (fun x ↦ r x - γ) b
    (finiteRetirementTime P r α γ b n ω) ω

lemma discountedStoppedSum_coe_nat
    {S : Type*} (α : ℝ) (f : S → ℝ)
    (m : (ℕ → S) → ℕ) (ω : ℕ → S) :
    discountedStoppedSum α f (fun z ↦ (m z : ℕ∞)) ω =
      finiteRetirementSegment α f 0 (m ω) ω := by
  rw [discountedStoppedSum, finiteRetirementSegment,
    tsum_eq_sum (s := Finset.range (m ω))]
  · apply Finset.sum_congr rfl
    intro t ht
    simp only [Finset.mem_range] at ht
    simp [ht]
  · intro t ht
    simp only [Finset.mem_range, not_lt] at ht
    simp [not_lt_of_ge ht]

private lemma sum_range_ite_lt
    {m n : ℕ} (hmn : m ≤ n) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range n, if j < m then f j else 0) =
      ∑ j ∈ Finset.range m, f j := by
  symm
  calc
    (∑ j ∈ Finset.range m, f j) =
        ∑ j ∈ Finset.range m, if j < m then f j else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_range] at hj
          simp [hj]
    _ = ∑ j ∈ Finset.range n, if j < m then f j else 0 := by
      apply Finset.sum_subset (Finset.range_mono hmn)
      intro j hjn hjm
      simp only [Finset.mem_range, not_lt] at hjm
      simp [hjm]

lemma finiteRetirementPayoff_eq_sum_range
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    (b n : ℕ) (ω : ℕ → S) :
    finiteRetirementPayoff P r α γ b n ω =
      ∑ j ∈ Finset.range n,
        if j < finiteRetirementTime P r α γ b n ω then
          α ^ j * (r (ω (b + j)) - γ)
        else 0 := by
  rw [finiteRetirementPayoff, finiteRetirementSegment]
  exact (sum_range_ite_lt
    (finiteRetirementTime_le P r α γ b n ω)
    (fun j ↦ α ^ j * (r (ω (b + j)) - γ))).symm

lemma integrable_finiteRetirementPayoff
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) {r : S → ℝ} (hr : Measurable r)
    (α γ : ℝ) (b n : ℕ)
    (μ : Measure (ℕ → S))
    [IsFiniteMeasure μ]
    (hcoord : ∀ j < n, Integrable (fun ω ↦ r (ω (b + j))) μ) :
    Integrable (finiteRetirementPayoff P r α γ b n) μ := by
  rw [show finiteRetirementPayoff P r α γ b n =
      fun ω ↦ ∑ j ∈ Finset.range n,
        if j < finiteRetirementTime P r α γ b n ω then
          α ^ j * (r (ω (b + j)) - γ)
        else 0 by
          funext ω
          exact finiteRetirementPayoff_eq_sum_range P r α γ b n ω]
  apply integrable_finset_sum
  intro j hj
  have hset : MeasurableSet
      {ω : ℕ → S | j < finiteRetirementTime P r α γ b n ω} :=
    measurableSet_lt measurable_const
      (measurable_finiteRetirementTime P hr α γ b n)
  have hterm : Integrable
      (fun ω : ℕ → S ↦ α ^ j * (r (ω (b + j)) - γ)) μ :=
    ((hcoord j (Finset.mem_range.1 hj)).sub
      (integrable_const γ)).const_mul (α ^ j)
  rw [show (fun ω : ℕ → S ↦
      if j < finiteRetirementTime P r α γ b n ω then
        α ^ j * (r (ω (b + j)) - γ)
      else 0) =
      {ω : ℕ → S | j < finiteRetirementTime P r α γ b n ω}.indicator
        (fun ω ↦ α ^ j * (r (ω (b + j)) - γ)) by
          funext ω
          simp only [Set.indicator, Set.mem_setOf_eq, Pi.zero_apply]]
  exact hterm.indicator hset

lemma integrable_finiteRetirementSegment_random
    {S : Type*} [MeasurableSpace S]
    {r : S → ℝ} (hr : Measurable r)
    (α γ : ℝ) (m : (ℕ → S) → ℕ) (N : ℕ)
    (hlt : ∀ j, MeasurableSet {ω : ℕ → S | j < m ω})
    (hmN : ∀ ω, m ω ≤ N)
    (μ : Measure (ℕ → S)) [IsFiniteMeasure μ]
    (hcoord : ∀ j < N, Integrable (fun ω ↦ r (ω j)) μ) :
    Integrable
      (fun ω ↦ finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω)
      μ := by
  rw [show (fun ω ↦
      finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω) =
      fun ω ↦ ∑ j ∈ Finset.range N,
        if j < m ω then α ^ j * (r (ω j) - γ) else 0 by
          funext ω
          rw [finiteRetirementSegment]
          simpa using (sum_range_ite_lt (hmN ω)
            (fun j ↦ α ^ j * (r (ω (0 + j)) - γ))).symm]
  apply integrable_finsetSum
  intro j hj
  have hjN : j < N := Finset.mem_range.1 hj
  have hset : MeasurableSet {ω : ℕ → S | j < m ω} := hlt j
  have hterm : Integrable
      (fun ω : ℕ → S ↦ α ^ j * (r (ω j) - γ)) μ :=
    ((hcoord j hjN).sub (integrable_const γ)).const_mul (α ^ j)
  rw [show (fun ω : ℕ → S ↦
      if j < m ω then α ^ j * (r (ω j) - γ) else 0) =
      {ω : ℕ → S | j < m ω}.indicator
        (fun ω ↦ α ^ j * (r (ω j) - γ)) by
          funext ω
          simp only [Set.indicator, Set.mem_setOf_eq]]
  exact hterm.indicator hset

lemma discountedStoppedSum_finiteRetirementForcedTime
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    (n : ℕ) (ω : ℕ → S) :
    discountedStoppedSum α (fun y ↦ r y - γ)
        (fun ω ↦
          ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞)) ω =
      r (ω 0) - γ +
        α * finiteRetirementPayoff P r α γ 1 n ω := by
  rw [discountedStoppedSum_coe_nat]
  rw [show 1 + finiteRetirementTime P r α γ 1 n ω =
      finiteRetirementTime P r α γ 1 n ω + 1 by omega]
  rw [finiteRetirementSegment_succ]
  rfl

lemma markovChainMeasure_eq_traj_zero
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P] (x : S) :
    markovChainMeasure P x =
      Kernel.traj (markovChainStep P) 0
        (fun _ : Finset.Iic 0 ↦ x) := by
  rw [← markovChainKernel_apply, markovChainKernel, Kernel.comap_apply]

set_option maxHeartbeats 800000 in
theorem integral_finiteRetirementPayoff
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) (α γ : ℝ)
    (hpay : ∀ b n (x₀ : (j : Finset.Iic b) → S),
      Integrable (finiteRetirementPayoff P r α γ b n)
        (Kernel.traj (markovChainStep P) b x₀))
    (hpaySucc : ∀ b n (x₀ : (j : Finset.Iic b) → S),
      Integrable (finiteRetirementPayoff P r α γ (b + 1) n)
        (Kernel.traj (markovChainStep P) b x₀)) :
    ∀ b n (x₀ : (j : Finset.Iic b) → S),
      (∫ ω, finiteRetirementPayoff P r α γ b n ω
          ∂Kernel.traj (markovChainStep P) b x₀) =
        gittinsFiniteRetirementValue P r α γ n
          (x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩) := by
  intro b n
  induction n generalizing b with
  | zero =>
      intro x₀
      simp [finiteRetirementPayoff, finiteRetirementTime,
        finiteRetirementSegment, gittinsFiniteRetirementValue]
  | succ n ih =>
      intro x₀
      let x : S := x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩
      let c : ℝ :=
        r x - γ +
          α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P x
      have hfix :
          (∫ ω, finiteRetirementPayoff P r α γ b (n + 1) ω
              ∂Kernel.traj (markovChainStep P) b x₀) =
            ∫ ω,
              finiteRetirementPayoff P r α γ b (n + 1)
                (Function.updateFinset ω (Finset.Iic b) x₀)
              ∂Kernel.traj (markovChainStep P) b x₀ :=
        Kernel.integral_traj
          (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
          x₀ (hpay b (n + 1) x₀).1
      rw [hfix]
      by_cases hc : 0 ≤ c
      · have hpath :
            (fun ω ↦
              finiteRetirementPayoff P r α γ b (n + 1)
                (Function.updateFinset ω (Finset.Iic b) x₀)) =
              fun ω ↦
                r x - γ +
                  α * finiteRetirementPayoff P r α γ (b + 1) n ω := by
          funext ω
          rw [finiteRetirementPayoff,
            finiteRetirementSegment_time_succ]
          have hxb :
              Function.updateFinset ω (Finset.Iic b) x₀ b = x := by
            simp [Function.updateFinset, x]
          rw [hxb]
          rw [if_pos hc]
          rw [finiteRetirementPayoff]
          rw [finiteRetirementTime_updateFinset_before
            P r α γ ω (by omega) x₀]
          rw [finiteRetirementSegment_updateFinset_before
            α (fun z ↦ r z - γ) ω (by omega) x₀]
        rw [hpath]
        rw [integral_add
          (integrable_const (r x - γ))
          ((hpaySucc b n x₀).const_mul α)]
        rw [integral_const_mul]
        have hdecomp :=
          Kernel.integral_traj_partialTraj
            (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
            (Nat.le_succ b)
            (hpaySucc b n x₀)
        have hchild :
            (∫ ω, finiteRetirementPayoff P r α γ (b + 1) n ω
                ∂Kernel.traj (markovChainStep P) b x₀) =
              ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P x := by
          rw [← hdecomp]
          have hinner :
              (fun z : (j : Finset.Iic (b + 1)) → S ↦
                ∫ ω, finiteRetirementPayoff P r α γ (b + 1) n ω
                  ∂Kernel.traj (markovChainStep P) (b + 1) z) =
                fun z ↦
                  gittinsFiniteRetirementValue P r α γ n
                    (z ⟨b + 1, Finset.mem_Iic.2 le_rfl⟩) := by
            funext z
            exact ih (b + 1) z
          rw [hinner]
          exact integral_partialTraj_succ_current P
            (gittinsFiniteRetirementValue P r α γ n)
            (measurable_gittinsFiniteRetirementValue P hr α γ n).stronglyMeasurable
            b x₀
        rw [hchild]
        simpa [gittinsFiniteRetirementValue, x, c] using
          (max_eq_right hc).symm
      · have hpath :
            (fun ω ↦
              finiteRetirementPayoff P r α γ b (n + 1)
                (Function.updateFinset ω (Finset.Iic b) x₀)) =
              fun _ ↦ 0 := by
          funext ω
          rw [finiteRetirementPayoff,
            finiteRetirementSegment_time_succ]
          have hxb :
              Function.updateFinset ω (Finset.Iic b) x₀ b = x := by
            simp [Function.updateFinset, x]
          rw [hxb]
          rw [if_neg hc]
        rw [hpath]
        have hc' : c ≤ 0 := (lt_of_not_ge hc).le
        simpa [gittinsFiniteRetirementValue, x, c] using hc'

theorem integral_finiteRetirementPayoff_next
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) (α γ : ℝ)
    (hpay : ∀ b n (x₀ : (j : Finset.Iic b) → S),
      Integrable (finiteRetirementPayoff P r α γ b n)
        (Kernel.traj (markovChainStep P) b x₀))
    (hpaySucc : ∀ b n (x₀ : (j : Finset.Iic b) → S),
      Integrable (finiteRetirementPayoff P r α γ (b + 1) n)
        (Kernel.traj (markovChainStep P) b x₀))
    (b n : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    (∫ ω, finiteRetirementPayoff P r α γ (b + 1) n ω
        ∂Kernel.traj (markovChainStep P) b x₀) =
      ∫ y, gittinsFiniteRetirementValue P r α γ n y
        ∂P (x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩) := by
  have hdecomp :=
    Kernel.integral_traj_partialTraj
      (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
      (Nat.le_succ b)
      (hpaySucc b n x₀)
  rw [← hdecomp]
  have hinner :
      (fun z : (j : Finset.Iic (b + 1)) → S ↦
        ∫ ω, finiteRetirementPayoff P r α γ (b + 1) n ω
          ∂Kernel.traj (markovChainStep P) (b + 1) z) =
        fun z ↦
          gittinsFiniteRetirementValue P r α γ n
            (z ⟨b + 1, Finset.mem_Iic.2 le_rfl⟩) := by
    funext z
    exact integral_finiteRetirementPayoff P hr α γ hpay hpaySucc
      (b + 1) n z
  rw [hinner]
  exact integral_partialTraj_succ_current P
    (gittinsFiniteRetirementValue P r α γ n)
    (measurable_gittinsFiniteRetirementValue P hr α γ n).stronglyMeasurable
    b x₀

theorem integral_discountedStoppedSum_finiteRetirementForcedTime
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) (α γ : ℝ)
    (hpay : ∀ b n (x₀ : (j : Finset.Iic b) → S),
      Integrable (finiteRetirementPayoff P r α γ b n)
        (Kernel.traj (markovChainStep P) b x₀))
    (hpaySucc : ∀ b n (x₀ : (j : Finset.Iic b) → S),
      Integrable (finiteRetirementPayoff P r α γ (b + 1) n)
        (Kernel.traj (markovChainStep P) b x₀))
    (n : ℕ) (x : S) :
    (∫ ω, discountedStoppedSum α (fun y ↦ r y - γ)
        (fun ω ↦
          ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞)) ω
        ∂markovChainMeasure P x) =
      r x - γ +
        α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P x := by
  rw [markovChainMeasure_eq_traj_zero]
  rw [show (fun ω ↦ discountedStoppedSum α (fun y ↦ r y - γ)
      (fun ω ↦
        ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞)) ω) =
      fun ω ↦ r (ω 0) - γ +
        α * finiteRetirementPayoff P r α γ 1 n ω by
          funext ω
          exact discountedStoppedSum_finiteRetirementForcedTime
            P r α γ n ω]
  let x₀ : (j : Finset.Iic 0) → S := fun _ ↦ x
  have hr0 : Measurable (fun ω : ℕ → S ↦ r (ω 0)) :=
    hr.comp (measurable_pi_apply 0)
  have hsm :
      AEStronglyMeasurable
        (fun ω : ℕ → S ↦
          r (ω 0) - γ +
            α * finiteRetirementPayoff P r α γ 1 n ω)
        (Kernel.traj (markovChainStep P) 0 x₀) :=
    (hr0.aestronglyMeasurable.sub aestronglyMeasurable_const).add
      ((hpaySucc 0 n x₀).1.const_mul α)
  rw [Kernel.integral_traj
    (X := fun _ : ℕ ↦ S) (κ := markovChainStep P) x₀ hsm]
  have hupdated :
      (fun ω : ℕ → S ↦
        r ((Function.updateFinset ω (Finset.Iic 0) x₀) 0) - γ +
          α * finiteRetirementPayoff P r α γ 1 n
            (Function.updateFinset ω (Finset.Iic 0) x₀)) =
        fun ω ↦
          r x - γ + α * finiteRetirementPayoff P r α γ 1 n ω := by
    funext ω
    have hpayoff :
        finiteRetirementPayoff P r α γ 1 n
            (Function.updateFinset ω (Finset.Iic 0) x₀) =
          finiteRetirementPayoff P r α γ 1 n ω := by
      rw [finiteRetirementPayoff]
      rw [finiteRetirementTime_updateFinset_before
        P r α γ ω (by omega : 0 < 1) x₀]
      rw [finiteRetirementSegment_updateFinset_before
        α (fun z ↦ r z - γ) ω (by omega : 0 < 1) x₀]
      rfl
    rw [hpayoff]
    simp [Function.updateFinset, x₀]
  rw [hupdated]
  rw [integral_add (integrable_const (r x - γ))
    ((hpaySucc 0 n x₀).const_mul α)]
  rw [integral_const_mul]
  rw [integral_finiteRetirementPayoff_next P hr α γ hpay hpaySucc
    0 n x₀]
  simp [x₀]

noncomputable def trajectoryStateMarginal
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (b t : ℕ) (x₀ : (j : Finset.Iic b) → S) : Measure S :=
  (Kernel.partialTraj (X := fun _ : ℕ ↦ S)
      (markovChainStep P) b (b + t) x₀).map
    (fun z ↦ z ⟨b + t, Finset.mem_Iic.2 le_rfl⟩)

lemma trajectoryStateMarginal_zero
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (b : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    trajectoryStateMarginal P b 0 x₀ =
      Measure.dirac (x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩) := by
  simp only [trajectoryStateMarginal, Nat.add_zero,
    Kernel.partialTraj_self, Kernel.id_apply]
  rw [Measure.map_dirac' (by fun_prop)]

private lemma map_bind_kernel
    {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (f : A → B) (hf : Measurable f)
    (K : Kernel B C) :
    (μ.map f).bind K = μ.bind (fun x ↦ K (f x)) := by
  rw [Measure.bind, Measure.bind, Measure.map_map]
  · rfl
  · exact K.measurable
  · exact hf

lemma trajectoryStateMarginal_succ
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (b t : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    trajectoryStateMarginal P b (t + 1) x₀ =
      (trajectoryStateMarginal P b t x₀).bind P := by
  rw [trajectoryStateMarginal, trajectoryStateMarginal]
  simp only [Nat.add_succ]
  rw [← Kernel.map_apply _ (by fun_prop)]
  rw [Kernel.partialTraj_succ_eq_comp (by omega : b ≤ b + t)]
  rw [Kernel.map_comp]
  rw [Kernel.map_partialTraj_succ_self]
  rw [Kernel.comp_apply]
  rw [markovChainStep]
  rw [map_bind_kernel
    (Kernel.partialTraj (X := fun _ : ℕ ↦ S)
      (markovChainStep P) b (b + t) x₀)
    (fun z ↦ z ⟨b + t, Finset.mem_Iic.2 le_rfl⟩)
    (by fun_prop) P]
  apply Measure.bind_congr_right
  filter_upwards with z
  rw [Kernel.comap_apply]

lemma trajectoryStateMarginal_eq_from_current
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (b t : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    trajectoryStateMarginal P b t x₀ =
      trajectoryStateMarginal P 0 t
        (fun _ : Finset.Iic 0 ↦
          x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩) := by
  induction t with
  | zero =>
      rw [trajectoryStateMarginal_zero, trajectoryStateMarginal_zero]
  | succ t ih =>
      rw [trajectoryStateMarginal_succ,
        trajectoryStateMarginal_succ, ih]

lemma map_traj_eval_eq_trajectoryStateMarginal
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (b t : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    (Kernel.traj (X := fun _ : ℕ ↦ S) (markovChainStep P) b x₀).map
        (fun ω ↦ ω (b + t)) =
      trajectoryStateMarginal P b t x₀ := by
  rw [trajectoryStateMarginal]
  rw [show (fun ω : ℕ → S ↦ ω (b + t)) =
      (fun z : (j : Finset.Iic (b + t)) → S ↦
        z ⟨b + t, Finset.mem_Iic.2 le_rfl⟩) ∘
      Preorder.frestrictLe (π := fun _ : ℕ ↦ S) (b + t) by rfl]
  rw [← Measure.map_map]
  · have hproj :=
      Kernel.traj_map_frestrictLe_apply
        (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
        b (b + t) x₀
    rw [hproj]
  · fun_prop
  · fun_prop

lemma map_traj_eval_eq_map_markovChainMeasure_eval
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (b t : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    (Kernel.traj (X := fun _ : ℕ ↦ S) (markovChainStep P) b x₀).map
        (fun ω ↦ ω (b + t)) =
      (markovChainMeasure P
        (x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩)).map
          (fun ω ↦ ω t) := by
  rw [markovChainMeasure_eq_traj_zero]
  calc
    (Kernel.traj (X := fun _ : ℕ ↦ S)
        (markovChainStep P) b x₀).map (fun ω ↦ ω (b + t)) =
        trajectoryStateMarginal P b t x₀ :=
      map_traj_eval_eq_trajectoryStateMarginal P b t x₀
    _ = trajectoryStateMarginal P 0 t
        (fun _ : Finset.Iic 0 ↦
          x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩) :=
      trajectoryStateMarginal_eq_from_current P b t x₀
    _ = (Kernel.traj (X := fun _ : ℕ ↦ S) (markovChainStep P) 0
        (fun _ : Finset.Iic 0 ↦
          x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩)).map
          (fun ω ↦ ω t) := by
      simpa using
        (map_traj_eval_eq_trajectoryStateMarginal P 0 t
          (fun _ : Finset.Iic 0 ↦
            x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩)).symm

lemma constNat_isTrajStoppingTime
    {S : Type*} [MeasurableSpace S] (m : ℕ) :
    IsTrajStoppingTime (fun _ : ℕ → S ↦ (m : ℕ∞)) := by
  intro t
  by_cases hmt : m ≤ t
  · convert MeasurableSet.univ
    ext ω
    simp [hmt]
  · convert MeasurableSet.empty
    ext ω
    simp [hmt]

lemma discountedStoppedSum_const_succ
    {S : Type*} (α : ℝ) (f : S → ℝ) (n : ℕ) (ω : ℕ → S) :
    discountedStoppedSum α f (fun _ ↦ ((n + 1 : ℕ) : ℕ∞)) ω =
      discountedStoppedSum α f (fun _ ↦ (n : ℕ∞)) ω +
        α ^ n * f (ω n) := by
  rw [discountedStoppedSum_coe_nat,
    discountedStoppedSum_coe_nat,
    finiteRetirementSegment, finiteRetirementSegment]
  rw [Finset.sum_range_succ]
  simp

lemma integrable_markovChain_eval_of_discounted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (x : S) (t : ℕ) :
    Integrable (fun ω : ℕ → S ↦ r (ω t))
      (markovChainMeasure P x) := by
  have hsucc := integrable_discountedStoppedSum P hr hα0.le hint x
    (constNat_isTrajStoppingTime (S := S) (t + 1))
  have hprev := integrable_discountedStoppedSum P hr hα0.le hint x
    (constNat_isTrajStoppingTime (S := S) t)
  have hdiff := hsucc.sub hprev
  have heq :
      (fun ω : ℕ → S ↦
        discountedStoppedSum α r
            (fun _ ↦ ((t + 1 : ℕ) : ℕ∞)) ω -
          discountedStoppedSum α r (fun _ ↦ (t : ℕ∞)) ω) =
        fun ω ↦ α ^ t * r (ω t) := by
    funext ω
    rw [discountedStoppedSum_const_succ]
    ring
  change Integrable (fun ω : ℕ → S ↦
      discountedStoppedSum α r
          (fun _ ↦ ((t + 1 : ℕ) : ℕ∞)) ω -
        discountedStoppedSum α r (fun _ ↦ (t : ℕ∞)) ω)
      (markovChainMeasure P x) at hdiff
  rw [heq] at hdiff
  have hscaled := hdiff.const_mul (α ^ t)⁻¹
  simpa [mul_assoc, pow_ne_zero t hα0.ne'] using hscaled

lemma integrable_traj_eval_of_discounted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (b t : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    Integrable (fun ω : ℕ → S ↦ r (ω (b + t)))
      (Kernel.traj (markovChainStep P) b x₀) := by
  have hmap :
      Integrable r
        ((markovChainMeasure P
          (x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩)).map
            (fun ω : ℕ → S ↦ ω t)) := by
    exact (integrable_map_measure hr.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).2
        (integrable_markovChain_eval_of_discounted
          P hr hα0 hint
          (x₀ ⟨b, Finset.mem_Iic.2 le_rfl⟩) t)
  rw [← map_traj_eval_eq_map_markovChainMeasure_eval P b t x₀] at hmap
  exact hmap.comp_measurable (measurable_pi_apply (b + t))

lemma integrable_finiteRetirementPayoff_of_discounted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (b n : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    Integrable (finiteRetirementPayoff P r α γ b n)
      (Kernel.traj (markovChainStep P) b x₀) := by
  apply integrable_finiteRetirementPayoff P hr α γ b n
  intro j hj
  exact integrable_traj_eval_of_discounted
    P hr hα0 hint b j x₀

lemma integrable_finiteRetirementPayoff_next_of_discounted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (b n : ℕ) (x₀ : (j : Finset.Iic b) → S) :
    Integrable (finiteRetirementPayoff P r α γ (b + 1) n)
      (Kernel.traj (markovChainStep P) b x₀) := by
  apply integrable_finiteRetirementPayoff P hr α γ (b + 1) n
  intro j hj
  simpa [Nat.add_assoc, Nat.add_comm 1 j] using
    (integrable_traj_eval_of_discounted
      P hr hα0 hint b (j + 1) x₀)

theorem integral_discountedStoppedSum_finiteRetirementForcedTime_of_discounted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (n : ℕ) (x : S) :
    (∫ ω, discountedStoppedSum α (fun y ↦ r y - γ)
        (fun ω ↦
          ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞)) ω
        ∂markovChainMeasure P x) =
      r x - γ +
        α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P x := by
  exact integral_discountedStoppedSum_finiteRetirementForcedTime
    P hr α γ
    (fun b n x₀ ↦
      integrable_finiteRetirementPayoff_of_discounted
        P hr hα0 hint γ b n x₀)
    (fun b n x₀ ↦
      integrable_finiteRetirementPayoff_next_of_discounted
        P hr hα0 hint γ b n x₀)
    n x

lemma finiteRetirementForcedTime_isStoppingTime
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) {r : S → ℝ} (hr : Measurable r)
    (α γ : ℝ) (n : ℕ) :
    IsTrajStoppingTime
      (fun ω ↦ ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞)) := by
  intro t
  cases t with
  | zero =>
      convert MeasurableSet.empty
      ext ω
      simp
  | succ t =>
      have h :=
        measurableSet_finiteRetirementTime_le P hr α γ 1 n t
      have heq : 1 + t = t + 1 := by omega
      rw [← heq]
      have hset :
          {ω | ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞) ≤
              ((1 + t : ℕ) : ℕ∞)} =
            {ω | finiteRetirementTime P r α γ 1 n ω ≤ t} := by
        ext ω
        norm_cast
        simp
      rw [hset]
      exact h

lemma gittinsRetirementCandidateSet_bddAbove
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hint : DiscountedRewardIntegrable P r α)
    (x : S) (γ : ℝ) :
    BddAbove (insert 0 {v : ℝ |
      ∃ τ : (ℕ → S) → ℕ∞,
        IsTrajStoppingTime τ ∧ (∀ ω, 1 ≤ τ ω) ∧
        v = ∫ ω, discountedStoppedSum α (fun y ↦ r y - γ) τ ω
          ∂markovChainMeasure P x}) := by
  let G : ℝ := ∑' t : ℕ, α ^ t
  let U : ℝ := (gittinsIndex P r α x - γ) * G
  refine ⟨max 0 U, ?_⟩
  intro v hv
  rcases hv with (rfl | ⟨τ, hτ, hτ1, rfl⟩)
  · exact le_max_left _ _
  · rw [integral_discountedStoppedSum_sub_charge
      P hr hα0.le hα1 hint x hτ]
    let den : ℝ :=
      ∫ ω, discountedStoppedSum α (fun _ : S ↦ 1) τ ω
        ∂markovChainMeasure P x
    let num : ℝ :=
      ∫ ω, discountedStoppedSum α r τ ω
        ∂markovChainMeasure P x
    have hbounds :=
      integral_discountedStoppedSum_one_bounds
        P hα0.le hα1 x hτ hτ1
    have hden : 0 < den := by
      dsimp [den]
      linarith [hbounds.1]
    have hdenG : den ≤ G := by
      exact hbounds.2
    have hratio : num / den ≤ gittinsIndex P r α x :=
      gittins_stopping_ratio_le_index
        P hr hα0 hα1 hint x τ hτ hτ1
    have hnum : num ≤ gittinsIndex P r α x * den := by
      rwa [div_le_iff₀ hden] at hratio
    have hnet :
        num - γ * den ≤
          (gittinsIndex P r α x - γ) * den := by
      nlinarith
    apply hnet.trans
    by_cases hδ : 0 ≤ gittinsIndex P r α x - γ
    · exact (mul_le_mul_of_nonneg_left hdenG hδ).trans
        (le_max_right _ _)
    · have hδ' : gittinsIndex P r α x - γ < 0 := lt_of_not_ge hδ
      have : (gittinsIndex P r α x - γ) * den ≤ 0 := by
        exact mul_nonpos_of_nonpos_of_nonneg hδ'.le hden.le
      exact this.trans (le_max_left _ _)

theorem gittinsFiniteRetirementValue_le_retirementValue
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (n : ℕ) (x : S) :
    gittinsFiniteRetirementValue P r α γ n x ≤
      gittinsRetirementValue P r α γ x := by
  let B : Set ℝ := insert 0 {v : ℝ |
    ∃ τ : (ℕ → S) → ℕ∞,
      IsTrajStoppingTime τ ∧ (∀ ω, 1 ≤ τ ω) ∧
      v = ∫ ω, discountedStoppedSum α (fun y ↦ r y - γ) τ ω
        ∂markovChainMeasure P x}
  have hBdd : BddAbove B :=
    gittinsRetirementCandidateSet_bddAbove
      P hr hα0 hα1 hint x γ
  have hzero : (0 : ℝ) ∈ B := Set.mem_insert 0 _
  have hzle : 0 ≤ gittinsRetirementValue P r α γ x := by
    rw [gittinsRetirementValue]
    change 0 ≤ sSup B
    exact le_csSup hBdd hzero
  cases n with
  | zero =>
      simpa [gittinsFiniteRetirementValue] using hzle
  | succ n =>
      let V : ℝ :=
        gittinsFiniteRetirementValue P r α γ (n + 1) x
      let c : ℝ :=
        r x - γ +
          α * ∫ y, gittinsFiniteRetirementValue P r α γ n y ∂P x
      have hV : V = max 0 c := by
        rfl
      by_cases hV0 : V = 0
      · simpa [V, hV0] using hzle
      · have hVnonneg : 0 ≤ V := by
          rw [hV]
          exact le_max_left _ _
        have hVpos : 0 < V := lt_of_le_of_ne hVnonneg (Ne.symm hV0)
        have hcpos : 0 < c := by
          by_contra hc
          have hcle : c ≤ 0 := le_of_not_gt hc
          have : V = 0 := by
            rw [hV, max_eq_left hcle]
          exact hV0 this
        let τ : (ℕ → S) → ℕ∞ :=
          fun ω ↦
            ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞)
        have hτ : IsTrajStoppingTime τ :=
          finiteRetirementForcedTime_isStoppingTime P hr α γ n
        have hτ1 : ∀ ω, 1 ≤ τ ω := by
          intro ω
          simp [τ]
        have hvalue :
            (∫ ω, discountedStoppedSum α (fun y ↦ r y - γ) τ ω
                ∂markovChainMeasure P x) = V := by
          rw [integral_discountedStoppedSum_finiteRetirementForcedTime_of_discounted
            P hr hα0 hint γ n x]
          rw [hV, max_eq_right hcpos.le]
        have hmem : V ∈ B := by
          right
          exact ⟨τ, hτ, hτ1, hvalue.symm⟩
        rw [gittinsRetirementValue]
        change V ≤ sSup B
        exact le_csSup hBdd hmem

noncomputable def finiteBellmanWealth
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    (N t : ℕ) (ω : ℕ → S) : ℝ :=
  let u := min t N
  finiteRetirementSegment α (fun x ↦ r x - γ) 0 u ω +
    α ^ u * gittinsFiniteRetirementValue P r α γ (N - u) (ω u)

lemma finiteBellmanWealth_of_le
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    {N t : ℕ} (ht : t ≤ N) (ω : ℕ → S) :
    finiteBellmanWealth P r α γ N t ω =
      finiteRetirementSegment α (fun x ↦ r x - γ) 0 t ω +
        α ^ t *
          gittinsFiniteRetirementValue P r α γ (N - t) (ω t) := by
  simp [finiteBellmanWealth, min_eq_left ht]

lemma finiteBellmanWealth_of_ge
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    {N t : ℕ} (ht : N ≤ t) (ω : ℕ → S) :
    finiteBellmanWealth P r α γ N t ω =
      finiteRetirementSegment α (fun x ↦ r x - γ) 0 N ω := by
  simp [finiteBellmanWealth, min_eq_right ht,
    gittinsFiniteRetirementValue]

lemma gittinsFiniteRetirementValue_nonneg
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) (r : S → ℝ) (α γ : ℝ) :
    ∀ n x, 0 ≤ gittinsFiniteRetirementValue P r α γ n x := by
  intro n x
  cases n with
  | zero => simp [gittinsFiniteRetirementValue]
  | succ n =>
      rw [gittinsFiniteRetirementValue]
      exact le_max_left _ _

lemma finiteBellmanWealth_stronglyAdapted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) {r : S → ℝ} (hr : Measurable r)
    (α γ : ℝ) (N : ℕ) :
    StronglyAdapted
      (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (finiteBellmanWealth P r α γ N) := by
  intro t
  rw [Filtration.piLE_eq_comap_frestrictLe]
  change StronglyMeasurable[trajectoryFiltration S t]
    (finiteBellmanWealth P r α γ N t)
  let u := min t N
  have hut : u ≤ t := min_le_left _ _
  apply Measurable.stronglyMeasurable
  rw [show finiteBellmanWealth P r α γ N t =
      fun ω ↦
        ∑ j ∈ Finset.range u,
            α ^ j * (r (ω j) - γ) +
          α ^ u *
            gittinsFiniteRetirementValue P r α γ (N - u) (ω u) by
        funext ω
        simp [finiteBellmanWealth, finiteRetirementSegment, u]]
  apply Measurable.add
  · apply Finset.measurable_sum
    intro j hj
    have hjt : j ≤ t := by
      have hju : j < u := Finset.mem_range.1 hj
      omega
    exact measurable_const.mul
      ((hr.comp (measurable_trajectory_eval_le hjt)).sub measurable_const)
  · exact measurable_const.mul
      ((measurable_gittinsFiniteRetirementValue
        P hr α γ (N - u)).comp
          (measurable_trajectory_eval_le hut))

lemma integral_traj_eval_succ
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (f : S → ℝ) (hf : StronglyMeasurable f)
    (t : ℕ) (x₀ : (j : Finset.Iic t) → S) :
    (∫ ω, f (ω (t + 1))
        ∂Kernel.traj (X := fun _ : ℕ ↦ S)
          (markovChainStep P) t x₀) =
      ∫ y, f y ∂P (x₀ ⟨t, Finset.mem_Iic.2 le_rfl⟩) := by
  rw [← MeasureTheory.integral_map_of_stronglyMeasurable
    (by fun_prop : Measurable (fun ω : ℕ → S ↦ ω (t + 1))) hf]
  rw [← Kernel.map_apply _ (by fun_prop)]
  rw [Kernel.map_traj_succ_self]
  rw [markovChainStep, Kernel.comap_apply]

theorem integrable_gittinsFiniteRetirementValue_along_traj
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) :
    ∀ n b t (x₀ : (j : Finset.Iic b) → S),
      Integrable
        (fun ω : ℕ → S ↦
          gittinsFiniteRetirementValue P r α γ n (ω (b + t)))
        (Kernel.traj (markovChainStep P) b x₀) := by
  intro n
  induction n with
  | zero =>
      intro b t x₀
      simp [gittinsFiniteRetirementValue]
  | succ n ih =>
      intro b t x₀
      let s := b + t
      let V : S → ℝ :=
        gittinsFiniteRetirementValue P r α γ n
      let K : S → ℝ := fun y ↦ ∫ z, V z ∂P y
      have hnext :
          Integrable (fun ω : ℕ → S ↦ V (ω (s + 1)))
            (Kernel.traj (markovChainStep P) b x₀) := by
        simpa [V, s, Nat.add_assoc] using ih b (t + 1) x₀
      have hcond :=
        Kernel.condExp_traj
          (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
          (a := b) (b := s) (by omega : b ≤ s)
          (x₀ := x₀) hnext
      let C : (ℕ → S) → ℝ :=
        MeasureTheory.condExp
          (Filtration.piLE (X := fun _ : ℕ ↦ S) s)
          (Kernel.traj (markovChainStep P) b x₀)
          (fun ω ↦ V (ω (s + 1)))
      have hcondInt :
          Integrable C
            (Kernel.traj (markovChainStep P) b x₀) :=
        integrable_condExp
      have heq :
          C =ᵐ[
              Kernel.traj (markovChainStep P) b x₀]
            fun ω ↦ K (ω s) := by
        change C =ᵐ[
            Kernel.traj (markovChainStep P) b x₀]
          (fun x ↦
            ∫ y, V (y (s + 1))
              ∂Kernel.traj (markovChainStep P) s
                (Preorder.frestrictLe s x)) at hcond
        filter_upwards [hcond] with ω hω
        rw [hω]
        exact integral_traj_eval_succ P V
          (measurable_gittinsFiniteRetirementValue
            P hr α γ n).stronglyMeasurable s
          (Preorder.frestrictLe s ω)
      have hK : Integrable (fun ω : ℕ → S ↦ K (ω s))
          (Kernel.traj (markovChainStep P) b x₀) :=
        hcondInt.congr heq
      have hrcoord :
          Integrable (fun ω : ℕ → S ↦ r (ω s))
            (Kernel.traj (markovChainStep P) b x₀) := by
        simpa [s] using
          integrable_traj_eval_of_discounted
            P hr hα0 hint b t x₀
      have htotal :
          Integrable
            (fun ω : ℕ → S ↦
              r (ω s) - γ + α * K (ω s))
            (Kernel.traj (markovChainStep P) b x₀) := by
        exact (hrcoord.sub (integrable_const γ)).add
          (hK.const_mul α)
      rw [show (fun ω : ℕ → S ↦
          gittinsFiniteRetirementValue P r α γ (n + 1) (ω (b + t))) =
          fun ω ↦ max 0 (r (ω s) - γ + α * K (ω s)) by
            funext ω
            simp [gittinsFiniteRetirementValue, s, V, K]]
      simpa [max_comm] using htotal.pos_part

theorem integrable_gittinsFiniteRetirementValue_kernel
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (n : ℕ) (x : S) :
    Integrable (gittinsFiniteRetirementValue P r α γ n) (P x) := by
  let x₀ : (j : Finset.Iic 0) → S := fun _ ↦ x
  have hpath :=
    integrable_gittinsFiniteRetirementValue_along_traj
      P hr hα0 hint γ n 0 1 x₀
  have hmap :
      (Kernel.traj (markovChainStep P) 0 x₀).map
          (fun ω : ℕ → S ↦ ω 1) = P x := by
    rw [← Kernel.map_apply _ (by fun_prop)]
    rw [Kernel.map_traj_succ_self]
    rw [markovChainStep, Kernel.comap_apply]
  have hpush :
      Integrable (gittinsFiniteRetirementValue P r α γ n)
        ((Kernel.traj (markovChainStep P) 0 x₀).map
          (fun ω : ℕ → S ↦ ω 1)) := by
    exact (integrable_map_measure
      (measurable_gittinsFiniteRetirementValue
        P hr α γ n).stronglyMeasurable.aestronglyMeasurable
      (measurable_pi_apply 1).aemeasurable).2 hpath
  rw [hmap] at hpush
  exact hpush

theorem integrable_finiteBellmanWealth_of_discounted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (N t : ℕ) (x : S) :
    Integrable (finiteBellmanWealth P r α γ N t)
      (markovChainMeasure P x) := by
  letI : IsProbabilityMeasure (markovChainMeasure P x) := by
    rw [← markovChainKernel_apply]
    infer_instance
  let u := min t N
  have hseg :
      Integrable
        (fun ω : ℕ → S ↦
          finiteRetirementSegment α (fun z ↦ r z - γ) 0 u ω)
        (markovChainMeasure P x) := by
    apply integrable_finiteRetirementSegment_random
      hr α γ (fun _ ↦ u) u
      (fun j ↦ by
        by_cases hju : j < u
        · convert MeasurableSet.univ <;> ext ω <;> simp [hju]
        · convert MeasurableSet.empty <;> ext ω <;> simp [hju])
      (fun _ ↦ le_rfl)
    intro j hj
    exact integrable_markovChain_eval_of_discounted
      P hr hα0 hint x j
  have hV :
      Integrable
        (fun ω : ℕ → S ↦
          gittinsFiniteRetirementValue P r α γ (N - u) (ω u))
        (markovChainMeasure P x) := by
    rw [markovChainMeasure_eq_traj_zero]
    simpa [u] using
      integrable_gittinsFiniteRetirementValue_along_traj
        P hr hα0 hint γ (N - u) 0 u
          (fun _ : Finset.Iic 0 ↦ x)
  rw [show finiteBellmanWealth P r α γ N t =
      fun ω ↦
        finiteRetirementSegment α (fun z ↦ r z - γ) 0 u ω +
          α ^ u *
            gittinsFiniteRetirementValue P r α γ (N - u) (ω u) by
        funext ω
        simp [finiteBellmanWealth, u]]
  exact hseg.add (hV.const_mul (α ^ u))

lemma measurable_finiteRetirementSegment
    {S : Type*} [MeasurableSpace S]
    {q : S → ℝ} (hq : Measurable q) (α : ℝ) (b m : ℕ) :
    Measurable (finiteRetirementSegment α q b m) := by
  apply Finset.measurable_sum
  intro j hj
  exact measurable_const.mul
    (hq.comp (measurable_pi_apply (b + j)))

lemma finiteRetirementSegment_append
    {S : Type*} (α : ℝ) (q : S → ℝ)
    (b m : ℕ) (ω : ℕ → S) :
    finiteRetirementSegment α q b (m + 1) ω =
      finiteRetirementSegment α q b m ω +
        α ^ m * q (ω (b + m)) := by
  rw [finiteRetirementSegment, finiteRetirementSegment]
  rw [Finset.sum_range_succ]

lemma integral_finiteBellmanWealth_succ_le
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 ≤ α) (γ : ℝ)
    {N t : ℕ} (ht : t < N)
    (x : ℕ → S)
    (hV : Integrable
      (gittinsFiniteRetirementValue P r α γ (N - t - 1))
      (P (x t))) :
    (∫ ω, finiteBellmanWealth P r α γ N (t + 1) ω
        ∂Kernel.traj (markovChainStep P) t
          (Preorder.frestrictLe t x)) ≤
      finiteBellmanWealth P r α γ N t x := by
  let x₀ : (j : Finset.Iic t) → S :=
    Preorder.frestrictLe t x
  let V : S → ℝ :=
    gittinsFiniteRetirementValue P r α γ (N - t - 1)
  have ht1 : t + 1 ≤ N := by omega
  have hmwealth : Measurable
      (finiteBellmanWealth P r α γ N (t + 1)) := by
    rw [show finiteBellmanWealth P r α γ N (t + 1) =
        fun ω ↦
          finiteRetirementSegment α (fun z ↦ r z - γ) 0 (t + 1) ω +
            α ^ (t + 1) * V (ω (t + 1)) by
          funext ω
          rw [finiteBellmanWealth_of_le P r α γ ht1]
          congr 2]
    exact (measurable_finiteRetirementSegment
      (hr.sub measurable_const) α 0 (t + 1)).add
        (measurable_const.mul
          ((measurable_gittinsFiniteRetirementValue
            P hr α γ (N - t - 1)).comp
              (measurable_pi_apply (t + 1))))
  have hfix :=
    Kernel.integral_traj
      (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
      x₀ hmwealth.stronglyMeasurable.aestronglyMeasurable
  rw [hfix]
  have hfun :
      (fun ω : ℕ → S ↦
        finiteBellmanWealth P r α γ N (t + 1)
          (Function.updateFinset ω (Finset.Iic t) x₀)) =
        fun ω ↦
          finiteRetirementSegment α (fun z ↦ r z - γ) 0 t x +
            α ^ t *
              (r (x t) - γ + α * V (ω (t + 1))) := by
    funext ω
    rw [finiteBellmanWealth_of_le P r α γ ht1]
    rw [finiteRetirementSegment_append]
    have hseg :
        finiteRetirementSegment α (fun z ↦ r z - γ) 0 t
            (Function.updateFinset ω (Finset.Iic t) x₀) =
          finiteRetirementSegment α (fun z ↦ r z - γ) 0 t x := by
      rw [finiteRetirementSegment, finiteRetirementSegment]
      apply Finset.sum_congr rfl
      intro j hj
      have hjt : j ≤ t := by
        have : j < t := Finset.mem_range.1 hj
        omega
      simp [Function.updateFinset, x₀, hjt]
    rw [hseg]
    have hcurrent :
        Function.updateFinset ω (Finset.Iic t) x₀ (0 + t) = x t := by
      simp [Function.updateFinset, x₀]
    rw [hcurrent]
    have hnext :
        Function.updateFinset ω (Finset.Iic t) x₀ (t + 1) =
          ω (t + 1) := by
      simp [Function.updateFinset]
    rw [hnext]
    dsimp [V]
    have hsub : N - (t + 1) = N - t - 1 := by omega
    rw [hsub, pow_succ]
    ring
  rw [hfun]
  have hVmap :
      Integrable V
        ((Kernel.traj (markovChainStep P) t x₀).map
          (fun ω : ℕ → S ↦ ω (t + 1))) := by
    have hmap :
        (Kernel.traj (markovChainStep P) t x₀).map
            (fun ω : ℕ → S ↦ ω (t + 1)) =
          P (x t) := by
      rw [← Kernel.map_apply _ (by fun_prop)]
      rw [Kernel.map_traj_succ_self]
      rw [markovChainStep, Kernel.comap_apply]
      simp [x₀]
    rw [hmap]
    exact hV
  have hVtraj : Integrable (fun ω : ℕ → S ↦ V (ω (t + 1)))
      (Kernel.traj (markovChainStep P) t x₀) :=
    hVmap.comp_measurable (measurable_pi_apply (t + 1))
  have hinner : Integrable
      (fun ω : ℕ → S ↦
        α ^ t * (r (x t) - γ + α * V (ω (t + 1))))
      (Kernel.traj (markovChainStep P) t x₀) := by
    simpa only [Pi.add_apply] using
      (((integrable_const (r (x t) - γ)).add
        (hVtraj.const_mul α)).const_mul (α ^ t))
  rw [integral_add
    (integrable_const
      (finiteRetirementSegment α (fun z ↦ r z - γ) 0 t x))
    hinner]
  rw [integral_const_mul]
  rw [integral_add
    (integrable_const (r (x t) - γ))
    (hVtraj.const_mul α)]
  rw [integral_const_mul]
  rw [integral_traj_eval_succ P V
    (measurable_gittinsFiniteRetirementValue
      P hr α γ (N - t - 1)).stronglyMeasurable t x₀]
  rw [finiteBellmanWealth_of_le P r α γ ht.le]
  have hbell :
      r (x t) - γ + α * ∫ y, V y ∂P (x t) ≤
        gittinsFiniteRetirementValue P r α γ (N - t) (x t) := by
    have hsub : N - t = (N - t - 1) + 1 := by omega
    rw [hsub, gittinsFiniteRetirementValue]
    exact le_max_right _ _
  have hscaled := mul_le_mul_of_nonneg_left hbell (pow_nonneg hα0 t)
  have hadd := add_le_add_left hscaled
    (finiteRetirementSegment α (fun z ↦ r z - γ) 0 t x)
  simpa [x₀] using hadd

theorem finiteBellmanWealth_supermartingale
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 ≤ α) (γ : ℝ)
    (N : ℕ) (x : S)
    (hV : ∀ n y,
      Integrable (gittinsFiniteRetirementValue P r α γ n) (P y))
    (hwealth : ∀ t,
      Integrable (finiteBellmanWealth P r α γ N t)
        (markovChainMeasure P x)) :
    Supermartingale
      (finiteBellmanWealth P r α γ N)
      (Filtration.piLE (X := fun _ : ℕ ↦ S))
      (markovChainMeasure P x) := by
  let x₀ : (j : Finset.Iic 0) → S := fun _ ↦ x
  rw [markovChainMeasure_eq_traj_zero] at hwealth ⊢
  apply supermartingale_nat
    (finiteBellmanWealth_stronglyAdapted P hr α γ N)
    hwealth
  intro t
  by_cases ht : t < N
  · have hcond :=
      Kernel.condExp_traj
        (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
        (a := 0) (b := t) (Nat.zero_le t)
        (x₀ := x₀) (hwealth (t + 1))
    filter_upwards [hcond] with ω hω
    rw [hω]
    exact integral_finiteBellmanWealth_succ_le
      P hr hα0 γ ht ω (hV (N - t - 1) (ω t))
  · have hNt : N ≤ t := le_of_not_gt ht
    have hfun :
        finiteBellmanWealth P r α γ N (t + 1) =
          finiteBellmanWealth P r α γ N t := by
      funext ω
      rw [finiteBellmanWealth_of_ge P r α γ (by omega)]
      rw [finiteBellmanWealth_of_ge P r α γ hNt]
    rw [hfun]
    have hadp :=
      finiteBellmanWealth_stronglyAdapted P hr α γ N
    rw [condExp_of_stronglyMeasurable
      (Filtration.le (Filtration.piLE (X := fun _ : ℕ ↦ S)) t)
      (hadp t) (hwealth t)]

theorem integral_discountedStoppedSum_nat_le_finiteRetirementValue
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (N : ℕ) (x : S)
    (m : (ℕ → S) → ℕ)
    (hm : IsTrajStoppingTime (fun ω ↦ (m ω : ℕ∞)))
    (hmN : ∀ ω, m ω ≤ N)
    (hV : ∀ n y,
      Integrable (gittinsFiniteRetirementValue P r α γ n) (P y))
    (hwealth : ∀ t,
      Integrable (finiteBellmanWealth P r α γ N t)
        (markovChainMeasure P x)) :
    (∫ ω, discountedStoppedSum α (fun y ↦ r y - γ)
        (fun ω ↦ (m ω : ℕ∞)) ω
        ∂markovChainMeasure P x) ≤
      gittinsFiniteRetirementValue P r α γ N x := by
  letI : IsProbabilityMeasure (markovChainMeasure P x) := by
    rw [← markovChainKernel_apply]
    infer_instance
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) :=
    Filtration.piLE (X := fun _ : ℕ ↦ S)
  let σ : (ℕ → S) → ℕ∞ := fun ω ↦ (m ω : ℕ∞)
  have hσ : IsStoppingTime ℱ σ := by
    intro t
    dsimp [ℱ, σ]
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact hm t
  have hzero : IsStoppingTime ℱ (fun _ : ℕ → S ↦ (0 : ℕ∞)) :=
    isStoppingTime_const ℱ 0
  have h0σ : (fun _ : ℕ → S ↦ (0 : ℕ∞)) ≤ σ := by
    intro ω
    exact bot_le
  have hσN : ∀ ω, σ ω ≤ (N : ℕ∞) := by
    intro ω
    change (m ω : ℕ∞) ≤ (N : ℕ∞)
    exact_mod_cast hmN ω
  have hsuper :=
    finiteBellmanWealth_supermartingale
      P hr hα0.le γ N x hV hwealth
  have hoptional :=
    MeasureTheory.Submartingale.expected_stoppedValue_mono hsuper.neg
      hzero hσ h0σ hσN
  have hwealthStop :
      Integrable
        (stoppedValue (finiteBellmanWealth P r α γ N) σ)
        (markovChainMeasure P x) :=
    by
      have hneg :=
        MeasureTheory.Submartingale.integrable_stoppedValue
          hsuper.neg hσ hσN
      have hnegneg := hneg.neg
      have heq :
          -stoppedValue (-finiteBellmanWealth P r α γ N) σ =
            stoppedValue (finiteBellmanWealth P r α γ N) σ := by
        funext ω
        simp [stoppedValue]
      rw [heq] at hnegneg
      exact hnegneg
  have hsegment :
      Integrable
        (fun ω ↦
          finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω)
        (markovChainMeasure P x) := by
    apply integrable_finiteRetirementSegment_random
      hr α γ m N
      (fun j ↦ by
        rw [show {ω : ℕ → S | j < m ω} =
            {ω : ℕ → S | (m ω : ℕ∞) ≤ (j : ℕ∞)}ᶜ by
              ext ω
              simp]
        have hfil :
            trajectoryFiltration S j ≤
              (inferInstance : MeasurableSpace (ℕ → S)) := by
          intro A hA
          rcases hA with ⟨B, hB, rfl⟩
          exact hB.preimage (by fun_prop)
        exact (hfil _ (hm j)).compl)
      hmN
    intro j hj
    exact integrable_markovChain_eval_of_discounted
      P hr hα0 hint x j
  have hpoint :
      ∀ ω,
        finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω ≤
          stoppedValue (finiteBellmanWealth P r α γ N) σ ω := by
    intro ω
    simp only [stoppedValue, σ]
    rw [show ((m ω : ℕ∞).untopA : ℕ) = m ω by simp]
    rw [finiteBellmanWealth_of_le P r α γ (hmN ω)]
    have hnonneg :
        0 ≤ α ^ m ω *
          gittinsFiniteRetirementValue P r α γ (N - m ω) (ω (m ω)) :=
      mul_nonneg (pow_nonneg hα0.le _) <|
        gittinsFiniteRetirementValue_nonneg P r α γ _ _
    linarith
  have hintle :
      (∫ ω,
          finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω
          ∂markovChainMeasure P x) ≤
        ∫ ω, stoppedValue (finiteBellmanWealth P r α γ N) σ ω
          ∂markovChainMeasure P x :=
    integral_mono hsegment hwealthStop hpoint
  rw [show (fun ω ↦ discountedStoppedSum α (fun y ↦ r y - γ)
      (fun ω ↦ (m ω : ℕ∞)) ω) =
      fun ω ↦
        finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω by
          funext ω
          exact discountedStoppedSum_coe_nat
            α (fun y ↦ r y - γ) m ω]
  calc
    _ ≤ ∫ ω, stoppedValue (finiteBellmanWealth P r α γ N) σ ω
          ∂markovChainMeasure P x := hintle
    _ ≤ ∫ ω, finiteBellmanWealth P r α γ N 0 ω
          ∂markovChainMeasure P x := by
      change (∫ ω, -finiteBellmanWealth P r α γ N 0 ω
          ∂markovChainMeasure P x) ≤
        ∫ ω, -stoppedValue (finiteBellmanWealth P r α γ N) σ ω
          ∂markovChainMeasure P x at hoptional
      rw [integral_neg, integral_neg] at hoptional
      exact neg_le_neg_iff.mp hoptional
    _ = gittinsFiniteRetirementValue P r α γ N x := by
      rw [markovChainMeasure_eq_traj_zero]
      let x₀ : (j : Finset.Iic 0) → S := fun _ ↦ x
      have hfix :=
        Kernel.integral_traj
          (X := fun _ : ℕ ↦ S) (κ := markovChainStep P)
          x₀
          ((measurable_gittinsFiniteRetirementValue
            P hr α γ N).comp
              (measurable_pi_apply 0)).stronglyMeasurable.aestronglyMeasurable
      rw [show (fun ω : ℕ → S ↦
          finiteBellmanWealth P r α γ N 0 ω) =
          fun ω ↦ gittinsFiniteRetirementValue P r α γ N (ω 0) by
            funext ω
            simp [finiteBellmanWealth, finiteRetirementSegment]]
      have hfix' :
          (∫ ω, gittinsFiniteRetirementValue P r α γ N (ω 0)
              ∂Kernel.traj (X := fun _ : ℕ ↦ S)
                (markovChainStep P) 0 x₀) =
            ∫ ω, gittinsFiniteRetirementValue P r α γ N
                ((Function.updateFinset ω (Finset.Iic 0) x₀) 0)
              ∂Kernel.traj (X := fun _ : ℕ ↦ S)
                (markovChainStep P) 0 x₀ := by
        simpa only [Function.comp_apply] using hfix
      rw [hfix']
      simp [Function.updateFinset, x₀]

theorem integral_discountedStoppedSum_nat_le_finiteRetirementValue_of_discounted
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint : DiscountedRewardIntegrable P r α)
    (γ : ℝ) (N : ℕ) (x : S)
    (m : (ℕ → S) → ℕ)
    (hm : IsTrajStoppingTime (fun ω ↦ (m ω : ℕ∞)))
    (hmN : ∀ ω, m ω ≤ N) :
    (∫ ω, discountedStoppedSum α (fun y ↦ r y - γ)
        (fun ω ↦ (m ω : ℕ∞)) ω
        ∂markovChainMeasure P x) ≤
      gittinsFiniteRetirementValue P r α γ N x := by
  exact integral_discountedStoppedSum_nat_le_finiteRetirementValue
    P hr hα0 hα1 hint γ N x m hm hmN
    (fun n y ↦ integrable_gittinsFiniteRetirementValue_kernel
      P hr hα0 hint γ n y)
    (fun t ↦ integrable_finiteBellmanWealth_of_discounted
      P hr hα0 hint γ N t x)

lemma integral_markovChain_eval_zero
    {S : Type*} [MeasurableSpace S]
    (P : Kernel S S) [IsMarkovKernel P]
    (f : S → ℝ) (hf : Measurable f) (x : S) :
    (∫ ω, f (ω 0) ∂markovChainMeasure P x) = f x := by
  rw [markovChainMeasure_eq_traj_zero]
  let x₀ : (j : Finset.Iic 0) → S := fun _ ↦ x
  have hsm :
      AEStronglyMeasurable
        (fun ω : ℕ → S ↦ f (ω 0))
        (Kernel.traj (markovChainStep P) 0 x₀) :=
    (hf.comp (measurable_pi_apply 0)).aestronglyMeasurable
  rw [Kernel.integral_traj
    (X := fun _ : ℕ ↦ S) (κ := markovChainStep P) x₀ hsm]
  rw [show (fun ω : ℕ → S ↦
      f ((Function.updateFinset ω (Finset.Iic 0) x₀) 0)) =
        fun _ ↦ f x by
      funext ω
      simp [Function.updateFinset, x₀]]
  simp

end BanditAlgorithm

open MeasureTheory ProbabilityTheory BanditAlgorithm AllocationIndices Filter Topology

namespace CorFH

noncomputable def Dval {S : Type*} [MeasurableSpace S] (P : Kernel S S) (r : S → ℝ) (α γ : ℝ)
    (n : ℕ) (y : S) : ℝ :=
  r y - γ + α * ∫ z, gittinsFiniteRetirementValue P r α γ n z ∂P y

noncomputable def ruleTime {S : Type*} [MeasurableSpace S] (P : Kernel S S) (r : S → ℝ)
    (α γ : ℝ) (n : ℕ) : (ℕ → S) → ℕ∞ :=
  fun ω ↦ ((1 + finiteRetirementTime P r α γ 1 n ω : ℕ) : ℕ∞)

set_option maxHeartbeats 1000000 in
theorem forced_le_Dval {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint : DiscountedRewardIntegrable P r α) (γ : ℝ) (n : ℕ) (y : S)
    (τ : (ℕ → S) → ℕ∞) (hτ : IsTrajStoppingTime τ) (hτ1 : ∀ ω, 1 ≤ τ ω)
    (hτn : ∀ ω, τ ω ≤ ((n + 1 : ℕ) : ℕ∞)) :
    (∫ ω, discountedStoppedSum α (fun z ↦ r z - γ) τ ω ∂markovChainMeasure P y) ≤
      Dval P r α γ n y := by
  letI : IsProbabilityMeasure (markovChainMeasure P y) := by
    rw [← markovChainKernel_apply]
    infer_instance
  set N := n + 1 with hN
  let m : (ℕ → S) → ℕ := fun ω ↦ (τ ω).toNat
  have hτm : τ = fun ω ↦ (m ω : ℕ∞) := by
    funext ω
    have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) (hτn ω)
    simp [m, ENat.coe_toNat hne]
  have hm : IsTrajStoppingTime (fun ω ↦ (m ω : ℕ∞)) := hτm ▸ hτ
  have hmN : ∀ ω, m ω ≤ N := by
    intro ω
    have h := hτn ω
    rw [hτm] at h
    dsimp only at h
    exact_mod_cast h
  have hm1 : ∀ ω, 1 ≤ m ω := by
    intro ω
    have h := hτ1 ω
    rw [hτm] at h
    dsimp only at h
    exact_mod_cast h
  rw [hτm]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) :=
    Filtration.piLE (X := fun _ : ℕ ↦ S)
  let σ : (ℕ → S) → ℕ∞ := fun ω ↦ (m ω : ℕ∞)
  have hσ : IsStoppingTime ℱ σ := by
    intro t
    dsimp [ℱ, σ]
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact hm t
  have hone : IsStoppingTime ℱ (fun _ : ℕ → S ↦ ((1 : ℕ) : ℕ∞)) :=
    isStoppingTime_const ℱ 1
  have h1σ : (fun _ : ℕ → S ↦ ((1 : ℕ) : ℕ∞)) ≤ σ := by
    intro ω
    change ((1 : ℕ) : ℕ∞) ≤ (m ω : ℕ∞)
    exact_mod_cast hm1 ω
  have hσN : ∀ ω, σ ω ≤ (N : ℕ∞) := by
    intro ω
    change (m ω : ℕ∞) ≤ (N : ℕ∞)
    exact_mod_cast hmN ω
  have hV : ∀ k z, Integrable (gittinsFiniteRetirementValue P r α γ k) (P z) :=
    fun k z ↦ integrable_gittinsFiniteRetirementValue_kernel P hr hα0 hint γ k z
  have hwealth : ∀ t, Integrable (finiteBellmanWealth P r α γ N t) (markovChainMeasure P y) :=
    fun t ↦ integrable_finiteBellmanWealth_of_discounted P hr hα0 hint γ N t y
  have hsuper := finiteBellmanWealth_supermartingale P hr hα0.le γ N y hV hwealth
  have hoptional :=
    MeasureTheory.Submartingale.expected_stoppedValue_mono hsuper.neg hone hσ h1σ hσN
  have hwealthStop :
      Integrable (stoppedValue (finiteBellmanWealth P r α γ N) σ) (markovChainMeasure P y) := by
    have hneg := MeasureTheory.Submartingale.integrable_stoppedValue hsuper.neg hσ hσN
    have hnegneg := hneg.neg
    have heq : -stoppedValue (-finiteBellmanWealth P r α γ N) σ =
        stoppedValue (finiteBellmanWealth P r α γ N) σ := by
      funext ω
      simp [stoppedValue]
    rw [heq] at hnegneg
    exact hnegneg
  have hsegment :
      Integrable (fun ω ↦ finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω)
        (markovChainMeasure P y) := by
    apply integrable_finiteRetirementSegment_random hr α γ m N
      (fun j ↦ by
        rw [show {ω : ℕ → S | j < m ω} = {ω : ℕ → S | (m ω : ℕ∞) ≤ (j : ℕ∞)}ᶜ by
              ext ω
              simp]
        have hfil : trajectoryFiltration S j ≤ (inferInstance : MeasurableSpace (ℕ → S)) := by
          intro A hA
          rcases hA with ⟨B, hB, rfl⟩
          exact hB.preimage (by fun_prop)
        exact (hfil _ (hm j)).compl)
      hmN
    intro j hj
    exact integrable_markovChain_eval_of_discounted P hr hα0 hint y j
  have hpoint : ∀ ω, finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω ≤
      stoppedValue (finiteBellmanWealth P r α γ N) σ ω := by
    intro ω
    simp only [stoppedValue, σ]
    rw [show ((m ω : ℕ∞).untopA : ℕ) = m ω by simp]
    rw [finiteBellmanWealth_of_le P r α γ (hmN ω)]
    have hnonneg : 0 ≤ α ^ m ω * gittinsFiniteRetirementValue P r α γ (N - m ω) (ω (m ω)) :=
      mul_nonneg (pow_nonneg hα0.le _) (gittinsFiniteRetirementValue_nonneg P r α γ _ _)
    linarith
  have hintle :
      (∫ ω, finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω ∂markovChainMeasure P y) ≤
        ∫ ω, stoppedValue (finiteBellmanWealth P r α γ N) σ ω ∂markovChainMeasure P y :=
    integral_mono hsegment hwealthStop hpoint
  rw [show (fun ω ↦ discountedStoppedSum α (fun z ↦ r z - γ) (fun ω ↦ (m ω : ℕ∞)) ω) =
      fun ω ↦ finiteRetirementSegment α (fun z ↦ r z - γ) 0 (m ω) ω by
        funext ω
        exact discountedStoppedSum_coe_nat α (fun z ↦ r z - γ) m ω]

  have hW1 : ∀ ω, finiteBellmanWealth P r α γ N 1 ω =
      (r (ω 0) - γ) + α * gittinsFiniteRetirementValue P r α γ n (ω 1) := by
    intro ω
    rw [finiteBellmanWealth_of_le P r α γ (by omega : 1 ≤ N)]
    simp [finiteRetirementSegment, hN]
  have hGint : Integrable (fun ω : ℕ → S ↦ gittinsFiniteRetirementValue P r α γ n (ω 1))
      (markovChainMeasure P y) := by
    rw [markovChainMeasure_eq_traj_zero]
    exact integrable_gittinsFiniteRetirementValue_along_traj P hr hα0 hint γ n 0 1 _
  have hGval : (∫ ω, gittinsFiniteRetirementValue P r α γ n (ω 1) ∂markovChainMeasure P y) =
      ∫ z, gittinsFiniteRetirementValue P r α γ n z ∂P y := by
    rw [markovChainMeasure_eq_traj_zero]
    have hmap : (Kernel.traj (markovChainStep P) 0 (fun _ : Finset.Iic 0 ↦ y)).map
        (fun ω : ℕ → S ↦ ω 1) = P y := by
      rw [← Kernel.map_apply _ (by fun_prop)]
      rw [Kernel.map_traj_succ_self]
      rw [markovChainStep, Kernel.comap_apply]
    rw [← hmap, integral_map (measurable_pi_apply 1).aemeasurable
      (measurable_gittinsFiniteRetirementValue P hr α γ n).stronglyMeasurable.aestronglyMeasurable]
  have hqint : Integrable (fun ω : ℕ → S ↦ r (ω 0) - γ) (markovChainMeasure P y) := by
    have h := (hwealth 1).sub (hGint.const_mul α)
    refine h.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.sub_apply, hW1]
    ring
  have hval : (∫ ω, finiteBellmanWealth P r α γ N 1 ω ∂markovChainMeasure P y) =
      Dval P r α γ n y := by
    simp_rw [hW1]
    rw [integral_add hqint (hGint.const_mul α), integral_const_mul, hGval]
    rw [integral_markovChain_eval_zero P (fun z ↦ r z - γ) (hr.sub measurable_const) y]
    rfl
  calc
    _ ≤ ∫ ω, stoppedValue (finiteBellmanWealth P r α γ N) σ ω ∂markovChainMeasure P y := hintle
    _ ≤ ∫ ω, finiteBellmanWealth P r α γ N 1 ω ∂markovChainMeasure P y := by
      change (∫ ω, -stoppedValue (finiteBellmanWealth P r α γ N)
          (fun _ : ℕ → S ↦ ((1 : ℕ) : ℕ∞)) ω ∂markovChainMeasure P y) ≤
        ∫ ω, -stoppedValue (finiteBellmanWealth P r α γ N) σ ω ∂markovChainMeasure P y
        at hoptional
      rw [integral_neg, integral_neg] at hoptional
      have h2 := neg_le_neg_iff.mp hoptional
      simp only [stoppedValue] at h2
      convert h2 using 3
      all_goals first | rfl | simp [stoppedValue]
    _ = Dval P r α γ n y := hval

section Rule

variable {S : Type*} [MeasurableSpace S] (P : Kernel S S) [IsMarkovKernel P]
  {r : S → ℝ} (hr : Measurable r) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
  (hint : DiscountedRewardIntegrable P r α)

include hr in
lemma rule_stop (γ : ℝ) (n : ℕ) : IsTrajStoppingTime (ruleTime P r α γ n) :=
  finiteRetirementForcedTime_isStoppingTime P hr α γ n

omit [IsMarkovKernel P] in
lemma rule_pos (γ : ℝ) (n : ℕ) : ∀ ω, 1 ≤ ruleTime P r α γ n ω := by
  intro ω
  unfold ruleTime
  exact_mod_cast (by omega : 1 ≤ 1 + finiteRetirementTime P r α γ 1 n ω)

omit [IsMarkovKernel P] in
lemma rule_le (γ : ℝ) (n : ℕ) : ∀ ω, ruleTime P r α γ n ω ≤ ((n + 1 : ℕ) : ℕ∞) := by
  intro ω
  unfold ruleTime
  have h := finiteRetirementTime_le P r α γ 1 n ω
  exact_mod_cast (by omega : 1 + finiteRetirementTime P r α γ 1 n ω ≤ n + 1)

include hr hα0 hint in
lemma rule_profit (γ : ℝ) (n : ℕ) (y : S) :
    (∫ ω, discountedStoppedSum α (fun z ↦ r z - γ) (ruleTime P r α γ n) ω
      ∂markovChainMeasure P y) = Dval P r α γ n y :=
  integral_discountedStoppedSum_finiteRetirementForcedTime_of_discounted P hr hα0 hint γ n y

include hr hα0 hα1 hint in
lemma ratio_bdd (n : ℕ) (y : S) :
    BddAbove {g : ℝ | ∃ τ : (ℕ → S) → ℕ∞, IsPositiveStoppingTime τ ∧ (∀ ω, τ ω ≤ (n : ℕ∞)) ∧
      g = stoppedRatio P r α τ y} := by
  refine ⟨gittinsIndex P r α y, ?_⟩
  rintro g ⟨τ, ⟨hτ, hτ1⟩, -, rfl⟩
  unfold stoppedRatio stoppedReward stoppedTime
  exact gittins_stopping_ratio_le_index P hr hα0 hα1 hint y τ hτ hτ1

include hr hα0 hα1 hint in
theorem Dval_nonneg_iff (γ : ℝ) (n : ℕ) (y : S) :
    0 ≤ Dval P r α γ n y ↔ γ ≤ GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1) y := by
  have hst := rule_stop P hr (α := α) γ n
  have hpos := rule_pos P (r := r) (α := α) γ n
  have hmem : stoppedRatio P r α (ruleTime P r α γ n) y ∈
      {g : ℝ | ∃ τ : (ℕ → S) → ℕ∞, IsPositiveStoppingTime τ ∧
        (∀ ω, τ ω ≤ ((n + 1 : ℕ) : ℕ∞)) ∧ g = stoppedRatio P r α τ y} :=
    ⟨_, ⟨hst, hpos⟩, rule_le P (r := r) (α := α) γ n, rfl⟩
  have h1α : 0 < 1 - α := by linarith
  constructor
  · intro hD
    have hprof := rule_profit P hr hα0 hint γ n y
    rw [integral_discountedStoppedSum_sub_charge P hr hα0.le hα1 hint y hst] at hprof
    obtain ⟨hW1, -⟩ := integral_discountedStoppedSum_one_bounds P hα0.le hα1 y hst hpos
    have hratio : γ ≤ stoppedRatio P r α (ruleTime P r α γ n) y := by
      unfold stoppedRatio stoppedReward stoppedTime
      rw [le_div_iff₀ (by linarith)]
      linarith
    exact le_trans hratio (le_csSup (ratio_bdd P hr hα0 hα1 hint (n + 1) y) hmem)
  · intro hγ
    by_contra hD
    push Not at hD
    have hsup : GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1) y ≤
        γ + Dval P r α γ n y * (1 - α) := by
      unfold GittinsDAI.IndexTheorem.finiteHorizonIndex
      apply csSup_le ⟨_, hmem⟩
      rintro g ⟨τ, ⟨hτ, hτ1⟩, hτn, rfl⟩
      have hK := forced_le_Dval P hr hα0 hα1 hint γ n y τ hτ hτ1 hτn
      rw [integral_discountedStoppedSum_sub_charge P hr hα0.le hα1 hint y hτ] at hK
      obtain ⟨hW1, hW2⟩ := integral_discountedStoppedSum_one_bounds P hα0.le hα1 y hτ hτ1
      rw [tsum_geometric_of_lt_one hα0.le hα1] at hW2
      unfold stoppedRatio stoppedReward stoppedTime
      set R := ∫ ω, discountedStoppedSum α r τ ω ∂markovChainMeasure P y
      set W := ∫ ω, discountedStoppedSum α (fun _ : S ↦ 1) τ ω ∂markovChainMeasure P y
      set D := Dval P r α γ n y
      have hW2' : W * (1 - α) ≤ 1 := by
        have h := mul_le_mul_of_nonneg_right hW2 h1α.le
        rwa [inv_mul_cancel₀ (ne_of_gt h1α)] at h
      have hprod : 0 ≤ D * (W * (1 - α) - 1) :=
        mul_nonneg_of_nonpos_of_nonpos hD.le (by linarith)
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have : Dval P r α γ n y * (1 - α) < 0 := mul_neg_of_neg_of_pos hD h1α
    linarith

omit [IsMarkovKernel P] in
theorem rule_struct (γ : ℝ) : ∀ (n b : ℕ) (ω : ℕ → S),
    (∀ j, j < finiteRetirementTime P r α γ b n ω →
      0 ≤ Dval P r α γ (n - j - 1) (ω (b + j))) ∧
    (finiteRetirementTime P r α γ b n ω < n →
      Dval P r α γ (n - finiteRetirementTime P r α γ b n ω - 1)
        (ω (b + finiteRetirementTime P r α γ b n ω)) < 0)
  | 0, b, ω => by simp [finiteRetirementTime]
  | n + 1, b, ω => by
      have ih := rule_struct γ n (b + 1) ω
      set T := finiteRetirementTime P r α γ (b + 1) n ω with hT
      rw [show finiteRetirementTime P r α γ b (n + 1) ω =
          if 0 ≤ Dval P r α γ n (ω b) then 1 + T else 0 by rfl]
      split_ifs with hc
      · constructor
        · intro j hj
          rcases j with _ | j
          · simpa using hc
          · have := ih.1 j (by omega)
            rw [show n + 1 - (j + 1) - 1 = n - j - 1 by omega,
              show b + (j + 1) = b + 1 + j by omega]
            exact this
        · intro hlt
          have := ih.2 (by omega)
          rw [show n + 1 - (1 + T) - 1 = n - T - 1 by omega,
            show b + (1 + T) = b + 1 + T by omega]
          exact this
      · constructor
        · intro j hj
          omega
        · intro _
          simpa using (lt_of_not_ge hc)

include hr hα0 hα1 hint in
theorem corollary_eq_rule (n : ℕ) (x : S) :
    GittinsDAI.IndexTheorem.corollaryStoppingTime P r α (n + 1) x =
      ruleTime P r α (GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1) x) n := by
  funext ω
  set γ := GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1) x with hγ
  set T := finiteRetirementTime P r α γ 1 n ω with hT
  have hTle : T ≤ n := finiteRetirementTime_le P r α γ 1 n ω
  obtain ⟨hcont, hstop⟩ := rule_struct P (r := r) (α := α) γ n 1 ω
  have hnot : ∀ t, 1 ≤ t → t < 1 + T →
      ¬ GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1 - t) (ω t) < γ := by
    intro t h1 h2
    have h := hcont (t - 1) (by omega)
    have hE := (Dval_nonneg_iff P hr hα0 hα1 hint γ (n - (t - 1) - 1) (ω (1 + (t - 1)))).1 h
    rw [show n - (t - 1) - 1 + 1 = n + 1 - t by omega, show 1 + (t - 1) = t by omega] at hE
    exact not_lt.2 hE
  unfold GittinsDAI.IndexTheorem.corollaryStoppingTime ruleTime
  rw [← hT]
  by_cases hTn : T < n
  · have hs := hstop hTn
    have hlt : GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1 - (1 + T)) (ω (1 + T)) < γ := by
      have hE := mt (Dval_nonneg_iff P hr hα0 hα1 hint γ (n - T - 1) (ω (1 + T))).2 (not_le.2 hs)
      rw [show n - T - 1 + 1 = n + 1 - (1 + T) by omega] at hE
      exact lt_of_not_ge hE
    have hinf : (⨅ t : {t : ℕ // 1 ≤ t ∧ t < n + 1 ∧
        GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1 - t) (ω t) < γ},
          ((t : ℕ) : ℕ∞)) = ((1 + T : ℕ) : ℕ∞) := by
      apply le_antisymm
      · exact iInf_le_of_le ⟨1 + T, by omega, by omega, hlt⟩ le_rfl
      · apply le_iInf
        rintro ⟨t, h1, h2, h3⟩
        by_contra hcon
        push Not at hcon
        have : t < 1 + T := by exact_mod_cast hcon
        exact hnot t h1 this h3
    rw [hinf]
    exact min_eq_right (by exact_mod_cast (by omega : 1 + T ≤ n + 1))
  · have hTeq : T = n := by omega
    have hinf : (⨅ t : {t : ℕ // 1 ≤ t ∧ t < n + 1 ∧
        GittinsDAI.IndexTheorem.finiteHorizonIndex P r α (n + 1 - t) (ω t) < γ},
          ((t : ℕ) : ℕ∞)) = ⊤ := by
      apply le_antisymm le_top
      apply le_iInf
      rintro ⟨t, h1, h2, h3⟩
      exact absurd h3 (hnot t h1 (by omega))
    rw [hinf, min_eq_left le_top, hTeq, add_comm]

end Rule

end CorFH

open CorFH GittinsDAI.IndexTheorem in
theorem solution {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    (P : Kernel S S) [IsMarkovKernel P] {r : S → ℝ} (hr : Measurable r) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hint : DiscountedRewardIntegrable P r α)
    (hm : ∀ m : ℕ, Measurable (finiteHorizonIndex P r α m))
    (M : ℕ) (hM : 1 ≤ M) (x : S) :
    IsPositiveStoppingTime (corollaryStoppingTime P r α M x) ∧
      (∀ ω, corollaryStoppingTime P r α M x ω ≤ (M : ℕ∞)) ∧
      stoppedRatio P r α (corollaryStoppingTime P r α M x) x = finiteHorizonIndex P r α M x := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  rw [corollary_eq_rule P hr hα0 hα1 hint n x]
  set γ := finiteHorizonIndex P r α (n + 1) x with hγ
  have hst := rule_stop P hr (α := α) γ n
  have hpos := rule_pos P (r := r) (α := α) γ n
  refine ⟨⟨hst, hpos⟩, rule_le P (r := r) (α := α) γ n, ?_⟩
  apply le_antisymm
  · exact le_csSup (ratio_bdd P hr hα0 hα1 hint (n + 1) x) ⟨_, ⟨hst, hpos⟩, rule_le P (r := r) (α := α) γ n, rfl⟩
  · have hD := (Dval_nonneg_iff P hr hα0 hα1 hint γ n x).2 le_rfl
    have hprof := rule_profit P hr hα0 hint γ n x
    rw [integral_discountedStoppedSum_sub_charge P hr hα0.le hα1 hint x hst] at hprof
    obtain ⟨hW1, -⟩ := integral_discountedStoppedSum_one_bounds P hα0.le hα1 x hst hpos
    unfold stoppedRatio stoppedReward stoppedTime
    rw [le_div_iff₀ (by linarith)]
    linarith
