-- Prove2me | solution 1 for OpenProblems.QEDE018.tileProb_le_witProb_add
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:39:20.306222+00:00
-- url     : https://prove2.me/submissions/4b486e97-1a9d-45ae-a39f-d38ab9aac5fb

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness
import Definitions.hex_00.hex_50.Def_QEDE018_window
import Theorems.hex_63.hex_df.Thm_OpenProblems_QEDE018_WindowCount_tileProb_le_allWitness_add_window
import Theorems.hex_24.hex_70.Thm_OpenProblems_QEDE018_WindowCount_windowBound_eventually_le
import Theorems.hex_7e.hex_91.Thm_OpenProblems_QEDE018_WindowCount_exactWitnessProb_le
import Theorems.hex_f5.hex_69.Thm_OpenProblems_QEDE018_witnessWeight_le

namespace OpenProblems.QEDE018
open scoped BigOperators

/-- Split the witnesses at the prescribed size cutoff and apply the finite union bound. -/
private theorem witProb_le_add_exact (c n K : ℕ) :
    witProb c n n ≤ witProb c n K +
      ∑ a ∈ Finset.Ioc K n, WindowCount.tupleProb c n (fun T => WindowCount.hasSize T a) := by
  classical
  let small (k : ℕ) : Finset (WindowCount.Tuple c n) :=
    Finset.univ.filter (fun T => HasSmallWitness T k)
  let exactSize (a : ℕ) : Finset (WindowCount.Tuple c n) :=
    Finset.univ.filter (fun T => WindowCount.hasSize T a)
  have hsub : small n ⊆ small K ∪ (Finset.Ioc K n).biUnion exactSize := by
    intro T hT
    have hw : HasSmallWitness T n :=
      (Finset.mem_filter.mp hT).2
    obtain ⟨a, ha, han, φ, r, u, h⟩ := hw
    apply Finset.mem_union.mpr
    by_cases haK : a ≤ K
    · left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, ha, haK, φ, r, u, h⟩⟩
    · right
      apply Finset.mem_biUnion.mpr
      exact ⟨a, Finset.mem_Ioc.mpr ⟨lt_of_not_ge haK, han⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨φ, r, u, h⟩⟩⟩
  have hcard : (small n).card ≤ (small K).card +
      ∑ a ∈ Finset.Ioc K n, (exactSize a).card :=
    calc
      (small n).card ≤ (small K ∪ (Finset.Ioc K n).biUnion exactSize).card :=
        Finset.card_le_card hsub
      _ ≤ (small K).card + ((Finset.Ioc K n).biUnion exactSize).card :=
        Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_left Finset.card_biUnion_le _
  have hsmall (k : ℕ) :
      Nat.card {T : WindowCount.Tuple c n // HasSmallWitness T k} = (small k).card := by
    simp only [small, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hexact (a : ℕ) :
      Nat.card {T : WindowCount.Tuple c n // WindowCount.hasSize T a} = (exactSize a).card := by
    simp only [exactSize, Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold witProb WindowCount.tupleProb
  simp only [hsmall, hexact]
  rw [← Finset.sum_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast hcard

open WindowCount

/-- At subcritical density, witnesses of a given positive size have probability at most
their size times the corresponding power of the density. -/
private theorem exactWitnessProb_le_size_mul_pow {c n a : ℕ} (hc : 1 ≤ c) (ha : 1 ≤ a)
    {l : ℝ} (hn : (n : ℝ) ≤ l * (c : ℝ) ^ 2) :
    tupleProb c n (fun T => hasSize T a) ≤ (a : ℝ) * l ^ a := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hw := witnessWeight_le a ha
  unfold witnessWeight at hw
  have hw' := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos a) : (0 : ℝ) < a.factorial)).mp hw
  have hf : a.factorial * n.choose a ≤ n ^ a := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n a
  have hf' : (a.factorial : ℝ) * n.choose a ≤ (n : ℝ) ^ a := by exact_mod_cast hf
  apply (exactWitnessProb_le c n a hc ha).trans
  apply (div_le_iff₀ (pow_pos hc' _)).mpr
  calc
    (n.choose a : ℝ) * transitivePairCount a ≤ n.choose a * ((a : ℝ) * a.factorial) :=
      mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg _)
    _ = a * ((a.factorial : ℝ) * n.choose a) := by ring
    _ ≤ a * (n : ℝ) ^ a := mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg _)
    _ ≤ a * (l * (c : ℝ) ^ 2) ^ a :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn _) (Nat.cast_nonneg _)
    _ = _ := by rw [mul_pow, pow_mul]; ring

/-- The weighted geometric tail beyond a fixed cutoff is uniformly small in its upper endpoint. -/
private theorem exists_witness_tail_cutoff {l δ : ℝ} (hl : 0 < l) (hl' : l < 1) (hδ : 0 < δ) :
    ∃ K : ℕ, ∀ n : ℕ, ∑ a ∈ Finset.Ioc K n, (a : ℝ) * l ^ a ≤ δ := by
  let r := Real.sqrt l
  have hr : 0 < r := Real.sqrt_pos.mpr hl
  have hrsq : r ^ 2 = l := Real.sq_sqrt hl.le
  have hr' : r < 1 := by nlinarith
  have hd : 0 < 1 - r := sub_pos.mpr hr'
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (mul_pos hδ (sq_pos_of_pos hd)) hr'
  refine ⟨K, fun n => ?_⟩
  have hcoef (a : ℕ) : (a : ℝ) * r ^ a ≤ 1 / (1 - r) := by
    calc
      (a : ℝ) * r ^ a = ∑ _i ∈ Finset.Ico 0 a, r ^ a := by simp
      _ ≤ ∑ i ∈ Finset.Ico 0 a, r ^ i := Finset.sum_le_sum fun i hi =>
        pow_le_pow_of_le_one hr.le hr'.le (Finset.mem_Ico.mp hi).2.le
      _ ≤ 1 / (1 - r) := by simpa only [pow_zero] using
          (geom_sum_Ico_le_of_lt_one (m := 0) (n := a) hr.le hr')
  rw [← Finset.Ico_add_one_add_one_eq_Ioc]
  calc
    ∑ a ∈ Finset.Ico (K + 1) (n + 1), (a : ℝ) * l ^ a
        ≤ ∑ a ∈ Finset.Ico (K + 1) (n + 1), r ^ a / (1 - r) := by
      apply Finset.sum_le_sum
      intro a _
      calc
        (a : ℝ) * l ^ a = ((a : ℝ) * r ^ a) * r ^ a := by rw [← hrsq, pow_two, mul_pow, mul_assoc]
        _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm (1 - r)⁻¹] using
                      (mul_le_mul_of_nonneg_right (hcoef a) (pow_nonneg hr.le a))
    _ ≤ (r ^ (K + 1) / (1 - r)) / (1 - r) := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right (geom_sum_Ico_le_of_lt_one hr.le hr') hd.le
    _ ≤ δ := by
      apply (div_le_iff₀ hd).mpr
      apply (div_le_iff₀ hd).mpr
      calc
        r ^ (K + 1) ≤ r ^ K := pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ K)
        _ ≤ δ * (1 - r) * (1 - r) := by simpa only [pow_two, mul_assoc] using hK.le

/-- For subcritical density, bounded periodic witnesses cover the plane tiling event
up to any prescribed error for all sufficiently large colour counts. -/
theorem tileProb_le_witProb_add (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ c : ℕ in Filter.atTop,
      tileProb c ⌊l * (c : ℝ) ^ 2⌋₊ ≤ witProb c ⌊l * (c : ℝ) ^ 2⌋₊ K + ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := exists_witness_tail_cutoff hl0 hl1 hhalf
  obtain ⟨c₀, hwindow⟩ := windowBound_eventually_le l hl0 hl1 (ε / 2) hhalf
  refine ⟨K, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop c₀, Filter.eventually_ge_atTop 1] with c hc₀ hc
  let n := ⌊l * (c : ℝ) ^ 2⌋₊
  have hn : (n : ℝ) ≤ l * (c : ℝ) ^ 2 := Nat.floor_le (mul_nonneg hl0.le (sq_nonneg _))
  have hcpos : 0 < (c : ℝ) := by exact_mod_cast (show 0 < c from hc)
  have hR : 1 ≤ radius c := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hcpos _)
  have hcover := tileProb_le_allWitness_add_window c n (radius c) hc hR l hl0.le hn
  have hsum : (∑ a ∈ Finset.Ioc K n, tupleProb c n (fun T => hasSize T a)) ≤ ε / 2 := by
    refine le_trans (Finset.sum_le_sum fun a ha => exactWitnessProb_le_size_mul_pow hc ?_ hn) (hK n)
    exact (Nat.zero_le K).trans_lt (Finset.mem_Ioc.mp ha).1
  change tileProb c n ≤ witProb c n K + ε
  linarith [witProb_le_add_exact c n K, hwindow c hc₀]

end OpenProblems.QEDE018

open OpenProblems.QEDE018 in
theorem solution (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ᶠ c : ℕ in Filter.atTop,
      tileProb c ⌊l * (c : ℝ) ^ 2⌋₊ ≤ witProb c ⌊l * (c : ℝ) ^ 2⌋₊ K + ε :=
  tileProb_le_witProb_add l hl0 hl1 ε hε
