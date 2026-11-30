-- Prove2me | solution 1 for MinSumFPT.lemma_13
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:06:46.322156+00:00
-- url     : https://prove2.me/submissions/6036eb23-2be9-4581-badd-293e20dbda71

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_97.hex_eb.Def_MinSumClust_cost
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_54.hex_2b.Def_MinSumFPT_Hyp1
import Definitions.hex_38.hex_9c.Def_MinSumFPT_labD
import Definitions.hex_0a.hex_03.Def_MinSumFPT_Delta


namespace MinSumFPT.IsoAux
open Finset

/-- dual lower bound: for a potential `v` with `v j - v i ≤ d i j`, every flow representing `z`
costs at least `⟨v, z⟩`. -/
lemma transNorm_ge_dot {n : ℕ} (d : Fin n → Fin n → ℝ) (v : Fin n → ℝ)
    (hv : ∀ i j, v j - v i ≤ d i j) (z : Fin n → ℝ)
    (hne : ∃ F : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ F i j) ∧
      z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    ∑ x, v x * z x ≤ PerturbedWF.transNorm d z := by
  unfold PerturbedWF.transNorm
  apply le_csInf
  · obtain ⟨F, hF0, hz⟩ := hne
    exact ⟨_, F, hF0, hz, rfl⟩
  · rintro c ⟨F, hF0, rfl, rfl⟩
    have key : ∑ x, v x * ((∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) :
          Fin n → ℝ) x)
        = ∑ i, ∑ j, F i j * (v j - v i) := by
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [key]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_comm (d i j)]
    exact mul_le_mul_of_nonneg_left (hv i j) (hF0 i j)

lemma transNorm_le_flow {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (z : Fin n → ℝ) (F : Fin n → Fin n → ℝ) (hF0 : ∀ i j, 0 ≤ F i j)
    (hz : z = ∑ i, ∑ j, F i j • (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ))) :
    PerturbedWF.transNorm d z ≤ ∑ i, ∑ j, d i j * F i j := by
  unfold PerturbedWF.transNorm
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro c ⟨G, hG0, -, rfl⟩
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hd0 i j) (hG0 i j)
  · exact ⟨F, hF0, hz, rfl⟩

/-- the star flow `y ↦ x` with masses `π y`. -/
lemma star_repr {n : ℕ} (x : Fin n) (π : Fin n → ℝ) (hπ1 : ∑ y, π y = 1) :
    unitVec x - π = ∑ i, ∑ j, (if j = x then π i else 0) •
      (Pi.single j (1 : ℝ) - Pi.single i (1 : ℝ)) := by
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, unitVec]
  have : ∀ i, ∑ j, (if j = x then π i else 0) *
      ((Pi.single j (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t)
      = π i * ((Pi.single x (1:ℝ) : Fin n → ℝ) t - (Pi.single i (1:ℝ) : Fin n → ℝ) t) := by
    intro i
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [Finset.sum_congr rfl fun i _ => this i]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ1, one_mul]
  congr 1
  simp [Pi.single_apply]

theorem transNorm_star {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x : Fin n) (π : Fin n → ℝ) (hπ0 : ∀ y, 0 ≤ π y) (hπ1 : ∑ y, π y = 1) :
    PerturbedWF.transNorm d (unitVec x - π) = ∑ y, π y * d x y := by
  obtain ⟨hdd, hd0, hds, hdt⟩ := hd
  have hrep := star_repr x π hπ1
  apply le_antisymm
  · refine (transNorm_le_flow d hd0 _ _ (fun i j => ?_) hrep).trans (le_of_eq ?_)
    · split_ifs <;> simp [hπ0]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [hds i x, mul_comm]
      · intro b _ hb; simp [hb]
      · simp
  · have h := transNorm_ge_dot d (fun t => - d x t) (fun i j => ?_) (unitVec x - π)
      ⟨_, fun i j => ?_, hrep⟩
    · refine le_of_eq_of_le ?_ h
      simp only [Pi.sub_apply, unitVec, mul_sub, Finset.sum_sub_distrib]
      have : ∑ t, -d x t * (Pi.single x (1:ℝ) : Fin n → ℝ) t = 0 := by
        rw [Finset.sum_eq_single x] <;> simp_all
      rw [this]
      simp [mul_comm]
    · have := hdt x i j
      have := hdt x j i
      linarith [hds i j]
    · split_ifs <;> simp [hπ0]

theorem transNorm_pair {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (x y : Fin n) : PerturbedWF.transNorm d (unitVec x - unitVec y) = d x y := by
  have h := transNorm_star d hd x (unitVec y) (fun t => by
    simp only [unitVec, Pi.single_apply]; split_ifs <;> norm_num) (by simp [unitVec])
  rw [h, Finset.sum_eq_single y]
  · simp [unitVec, hd.2.2.1 x y]
  · intro b _ hb; simp [unitVec, hb]
  · simp

lemma centroid_nonneg {n : ℕ} (C : Finset (Fin n)) (y : Fin n) : 0 ≤ centroid C y := by
  unfold centroid; split_ifs <;> positivity

lemma centroid_sum {n : ℕ} (C : Finset (Fin n)) (hC : C.Nonempty) : ∑ y, centroid C y = 1 := by
  unfold centroid
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  have : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  field_simp

theorem transNorm_centroid {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (C : Finset (Fin n)) (hC : C.Nonempty) (x : Fin n) :
    PerturbedWF.transNorm d (unitVec x - centroid C) = (1 / (C.card : ℝ)) * ∑ y ∈ C, d x y := by
  rw [transNorm_star d hd x _ (centroid_nonneg C) (centroid_sum C hC), Finset.mul_sum]
  unfold centroid
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp

end MinSumFPT.IsoAux



namespace MinSumFPT.L13Aux
open scoped Classical
open MinSumFPT Finset

/-! ## Generic facts on `cost` for a nonnegative symmetric `d` -/

lemma cost_eq {n : ℕ} (d : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    MinSumClust.cost d S = ∑ x ∈ S, ∑ y ∈ S, d x y := rfl

lemma cost_nonneg {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (S : Finset (Fin n)) : 0 ≤ MinSumClust.cost d S := by
  rw [cost_eq]; exact sum_nonneg fun x _ => sum_nonneg fun y _ => hd0 x y

lemma cost_mono {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    {S T : Finset (Fin n)} (h : S ⊆ T) : MinSumClust.cost d S ≤ MinSumClust.cost d T := by
  rw [cost_eq, cost_eq]
  calc ∑ x ∈ S, ∑ y ∈ S, d x y ≤ ∑ x ∈ S, ∑ y ∈ T, d x y :=
        sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg h fun y _ _ => hd0 x y
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, d x y :=
        sum_le_sum_of_subset_of_nonneg h fun x _ _ => sum_nonneg fun y _ => hd0 x y

/-- `cost(A ∪ B) ≤ cost(A) + 2 ∑_{p∈B} ∑_{q∈A} d(p,q) + cost(B)`. -/
lemma cost_union_le {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (hds : ∀ i j, d i j = d j i) (A B : Finset (Fin n)) :
    MinSumClust.cost d (A ∪ B) ≤
      MinSumClust.cost d A + 2 * ∑ p ∈ B, ∑ q ∈ A, d p q + MinSumClust.cost d B := by
  have hU : A ∪ B = A ∪ (B \ A) := by simp
  have hdisj : Disjoint A (B \ A) := disjoint_sdiff
  set B' := B \ A
  have hB' : B' ⊆ B := sdiff_subset
  have h1 : ∑ x ∈ A, ∑ y ∈ B', d x y = ∑ p ∈ B', ∑ q ∈ A, d p q := by
    rw [sum_comm]; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => hds q p
  have h2 : ∑ p ∈ B', ∑ q ∈ A, d p q ≤ ∑ p ∈ B, ∑ q ∈ A, d p q :=
    sum_le_sum_of_subset_of_nonneg hB' fun p _ _ => sum_nonneg fun q _ => hd0 p q
  have h3 : MinSumClust.cost d B' ≤ MinSumClust.cost d B := cost_mono d hd0 hB'
  rw [hU]
  simp only [cost_eq, sum_union hdisj, sum_add_distrib] at h3 ⊢
  linarith

/-- Cross term through a pivot `μ`. -/
lemma cross_le {n : ℕ} (d : Fin n → Fin n → ℝ) (hds : ∀ i j, d i j = d j i)
    (hdt : ∀ i j l, d i l ≤ d i j + d j l) (A B : Finset (Fin n)) (μ : Fin n) :
    ∑ p ∈ B, ∑ q ∈ A, d p q ≤
      (A.card : ℝ) * ∑ p ∈ B, d p μ + (B.card : ℝ) * ∑ q ∈ A, d q μ := by
  calc ∑ p ∈ B, ∑ q ∈ A, d p q ≤ ∑ p ∈ B, ∑ q ∈ A, (d p μ + d q μ) :=
        sum_le_sum fun p _ => sum_le_sum fun q _ => by
          have := hdt p μ q; rw [hds μ q] at this; exact this
    _ = _ := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]

lemma cost_le_star {n : ℕ} (d : Fin n → Fin n → ℝ) (hds : ∀ i j, d i j = d j i)
    (hdt : ∀ i j l, d i l ≤ d i j + d j l) (B : Finset (Fin n)) (μ : Fin n) :
    MinSumClust.cost d B ≤ 2 * (B.card : ℝ) * ∑ p ∈ B, d p μ := by
  have := cross_le d hds hdt B B μ
  rw [cost_eq]; linarith

/-- Markov bound (Claim 12 shape): if `∑_{x∈C} d(x,μ) ≤ |C| T` with `T > 0`, then at most
`|C|/s` points of `C` have `d(x, μ) ≥ s T`. -/
lemma markov_card {n : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (C : Finset (Fin n)) (μ : Fin n) (T s : ℝ) (hT : 0 < T)
    (hsum : ∑ x ∈ C, d x μ ≤ (C.card : ℝ) * T) :
    ((C.filter (fun x => s * T ≤ d x μ)).card : ℝ) * s ≤ C.card := by
  have h1 : ((C.filter (fun x => s * T ≤ d x μ)).card : ℝ) * (s * T) ≤
      ∑ x ∈ C.filter (fun x => s * T ≤ d x μ), d x μ := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2
  have h2 : ∑ x ∈ C.filter (fun x => s * T ≤ d x μ), d x μ ≤ ∑ x ∈ C, d x μ :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hd0 x μ
  have : ((C.filter (fun x => s * T ≤ d x μ)).card * s) * T ≤ (C.card : ℝ) * T := by
    nlinarith
  exact le_of_mul_le_mul_right this hT

/-! ## Facts specific to §2.4 -/

lemma clusterOf_nonempty {n k : ℕ} (σ : Fin n → Fin k) (hs : Function.Surjective σ) (i : Fin k) :
    (clusterOf σ i).Nonempty := by
  obtain ⟨x, hx⟩ := hs i
  exact ⟨x, by simp [clusterOf, hx]⟩

lemma cost_cluster_le_lab {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd0 : ∀ i j, 0 ≤ d i j)
    (σ : Fin n → Fin k) (i : Fin k) :
    MinSumClust.cost d (clusterOf σ i) ≤ labCost d σ := by
  unfold labCost
  exact single_le_sum (f := fun j => MinSumClust.cost d (clusterOf σ j))
    (fun j _ => cost_nonneg d hd0 _) (mem_univ i)

lemma mem_farSet {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (ε γ β : ℝ) (E : Estimates n k) (j : Fin k) (p : Fin n) :
    p ∈ farSet d ε γ β E j ↔ β⁻¹ ^ 7 * dblHat ε γ E j ≤ d p (E.muHat j) := by
  simp only [farSet, mem_filter, mem_univ, true_and, IsFarFor, IsFar, dblHat,
    MinSumFPT.IsoAux.transNorm_pair d hd]

lemma mem_clsSet {n k : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (ε γ β : ℝ) (E : Estimates n k) (j : Fin k) (p : Fin n) :
    p ∈ clsSet d ε γ β E j ↔ d p (E.muHat j) < β⁻¹ ^ 2 * dblHat ε γ E j := by
  simp only [clsSet, mem_filter, mem_univ, true_and, IsFarFor, IsFar, dblHat,
    MinSumFPT.IsoAux.transNorm_pair d hd, not_le]

/-- `Δ_C = cost(C)/|C|²`. -/
lemma Delta_eq {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (C : Finset (Fin n)) (hC : C.Nonempty) :
    Delta d C = MinSumClust.cost d C / (C.card : ℝ) ^ 2 := by
  have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold Delta
  simp only [MinSumFPT.IsoAux.transNorm_centroid d hd C hC, ← mul_sum]
  rw [cost_eq]
  field_simp

/-- The data of one cluster under Hypothesis 1 (α = 5). -/
structure ClusterData (c ch opt opth cost Δh γ ε : ℝ) (k : ℕ) : Prop where
  hc : 1 ≤ c
  hch1 : c ≤ ch
  hch2 : ch ≤ (1 + γ) * c
  hopt0 : 0 ≤ opt
  hopt1 : opt ≤ opth
  hopt2 : opth ≤ (1 + γ) * opt
  hcost0 : 0 ≤ cost
  hcost : cost ≤ opt
  hΔ : (cost / c ^ 2 ≤ Δh ∧ Δh ≤ (1 + γ) * (cost / c ^ 2)) ∨
    (cost / c ^ 2 ≤ γ * (opt / (k * c ^ 2)) ∧ γ * (opt / (k * c ^ 2)) ≤ Δh ∧
      Δh ≤ (1 + γ) * γ * (opt / (k * c ^ 2)))

lemma ClusterData.Δh_nonneg {c ch opt opth cost Δh γ ε : ℝ} {k : ℕ}
    (h : ClusterData c ch opt opth cost Δh γ ε k) (hγ : 0 ≤ γ) : 0 ≤ Δh := by
  have hc0 : 0 < c := lt_of_lt_of_le one_pos h.hc
  rcases h.hΔ with ⟨h1, -⟩ | ⟨-, h2, -⟩
  · exact le_trans (div_nonneg h.hcost0 (by positivity)) h1
  · exact le_trans (mul_nonneg hγ (div_nonneg h.hopt0 (by positivity))) h2

/-- the threshold of (13) dominates the averaged cost (used for Claim 12). -/
lemma ClusterData.thr_ge {c ch opt opth cost Δh γ ε : ℝ} {k : ℕ}
    (h : ClusterData c ch opt opth cost Δh γ ε k) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hk : 1 ≤ (k:ℝ)) :
    (ε / 20 * (opt / k) + 5 * cost) / c ^ 2 ≤
      ε * (1 + γ) ^ 2 / (4 * 5) * (opth / (k * ch ^ 2)) + 5 * Δh := by
  have hc0 : 0 < c := lt_of_lt_of_le one_pos h.hc
  have hch0 : 0 < ch := lt_of_lt_of_le hc0 h.hch1
  have hk0 : (0:ℝ) < k := by linarith
  have hA : ε / 20 * (opt / k) / c ^ 2 ≤ ε * (1 + γ) ^ 2 / (4 * 5) * (opth / (k * ch ^ 2)) := by
    have hch2' : ch ^ 2 ≤ (1 + γ) ^ 2 * c ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hch0.le h.hch2 2
    have e1 : ε / 20 * (opt / k) / c ^ 2 = ε / 20 * (opt / (k * c ^ 2)) := by
      field_simp
    have e2 : ε * (1 + γ) ^ 2 / (4 * 5) * (opth / (k * ch ^ 2)) =
        ε / 20 * ((1 + γ) ^ 2 * opth / (k * ch ^ 2)) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : opt * (k * ch ^ 2) ≤ opt * (k * ((1 + γ) ^ 2 * c ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hch2' hk0.le) h.hopt0
    have h2 : opt * (k * ((1 + γ) ^ 2 * c ^ 2)) ≤ (1 + γ) ^ 2 * opth * (k * c ^ 2) := by
      have : opt * (k * ((1 + γ) ^ 2 * c ^ 2)) = (1 + γ) ^ 2 * opt * (k * c ^ 2) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.hopt1 (by positivity))
        (by positivity)
    linarith
  have hB : 5 * cost / c ^ 2 ≤ 5 * Δh := by
    have : cost / c ^ 2 ≤ Δh := by
      rcases h.hΔ with ⟨h1, -⟩ | ⟨h1, h2, -⟩
      · exact h1
      · exact h1.trans h2
    rw [mul_div_assoc]; linarith
  rw [add_div]; linarith

/-- the threshold of (13) is at most `6 OPT/|C|²` (eq. (15)). -/
lemma ClusterData.thr_le {c ch opt opth cost Δh γ ε : ℝ} {k : ℕ}
    (h : ClusterData c ch opt opth cost Δh γ ε k) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1 / 100) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hk : 1 ≤ (k:ℝ)) :
    ε * (1 + γ) ^ 2 / (4 * 5) * (opth / (k * ch ^ 2)) + 5 * Δh ≤ 6 * (opt / c ^ 2) := by
  have hc0 : 0 < c := lt_of_lt_of_le one_pos h.hc
  have hch0 : 0 < ch := lt_of_lt_of_le hc0 h.hch1
  have hk0 : (0:ℝ) < k := by linarith
  set x := opt / c ^ 2 with hx
  have hx0 : 0 ≤ x := div_nonneg h.hopt0 (by positivity)
  have hA : opth / (k * ch ^ 2) ≤ (1 + γ) * x := by
    rw [div_le_iff₀ (by positivity), hx]
    have hch2 : c ^ 2 ≤ ch ^ 2 := pow_le_pow_left₀ hc0.le h.hch1 2
    have : (1 + γ) * (opt / c ^ 2) * (k * ch ^ 2) = (1 + γ) * opt * k * (ch ^ 2 / c ^ 2) := by
      field_simp
    rw [this]
    have h1 : 1 ≤ ch ^ 2 / c ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
    have h2 : opth ≤ (1 + γ) * opt * k := by
      have : (1 + γ) * opt ≤ (1 + γ) * opt * k := by
        have := mul_le_mul_of_nonneg_left hk (mul_nonneg (by linarith) h.hopt0 : 0 ≤ (1 + γ) * opt); linarith
      linarith [h.hopt2]
    calc opth ≤ (1 + γ) * opt * k := h2
      _ ≤ (1 + γ) * opt * k * (ch ^ 2 / c ^ 2) := by
          have : 0 ≤ (1 + γ) * opt * k :=
            mul_nonneg (mul_nonneg (by linarith) h.hopt0) hk0.le
          nlinarith
  have hcostx : cost / c ^ 2 ≤ x := by
    rw [hx]; exact div_le_div_of_nonneg_right h.hcost (by positivity)
  have hgx : γ * (opt / (k * c ^ 2)) ≤ γ * x := by
    apply mul_le_mul_of_nonneg_left _ hγ
    rw [hx]; apply div_le_div_of_nonneg_left h.hopt0 (by positivity)
    nlinarith [sq_nonneg c]
  have hB : Δh ≤ (1 + γ) * (1 + γ) * x := by
    rcases h.hΔ with ⟨-, h2⟩ | ⟨-, -, h2⟩
    · calc Δh ≤ (1 + γ) * (cost / c ^ 2) := h2
        _ ≤ (1 + γ) * x := mul_le_mul_of_nonneg_left hcostx (by positivity)
        _ ≤ (1 + γ) * (1 + γ) * x := by
            nlinarith [mul_nonneg hγ (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + γ) hx0)]
    · calc Δh ≤ (1 + γ) * (γ * (opt / (k * c ^ 2))) := by linarith
        _ ≤ (1 + γ) * (γ * x) := mul_le_mul_of_nonneg_left hgx (by positivity)
        _ ≤ (1 + γ) * (1 + γ) * x := by
            nlinarith [mul_nonneg hγ (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + γ) hx0),
              mul_nonneg hγ hx0]
  have hA' : ε * (1 + γ) ^ 2 / (4 * 5) * (opth / (k * ch ^ 2)) ≤
      ε * (1 + γ) ^ 2 / (4 * 5) * ((1 + γ) * x) := mul_le_mul_of_nonneg_left hA (by positivity)
  have hγ2 : (1 + γ) ^ 2 ≤ 2 := by nlinarith
  have : ε * (1 + γ) ^ 2 / (4 * 5) * ((1 + γ) * x) ≤ (1 / 5) * x := by
    have : ε * (1 + γ) ^ 2 * (1 + γ) ≤ 4 := by
      have h3 : ε * (1 + γ) ^ 2 ≤ 2 := by nlinarith
      nlinarith
    have : ε * (1 + γ) ^ 2 / (4 * 5) * ((1 + γ) * x) = (ε * (1 + γ) ^ 2 * (1 + γ)) / 20 * x := by
      ring
    rw [this]
    apply mul_le_mul_of_nonneg_right _ hx0
    linarith
  have h5 : (1 + γ) * (1 + γ) ≤ 103 / 100 := by nlinarith
  have := mul_le_mul_of_nonneg_right h5 hx0
  linarith

/-- The final arithmetic of Lemma 13. -/
lemma final_arith (s c T W S0 opt β γ K : ℝ) (hs0 : 0 ≤ s) (hc : 0 < c) (hT0 : 0 ≤ T)
    (hS0 : 0 ≤ S0) (hopt : 0 ≤ opt) (hβ : 0 < β) (hβ1 : β ≤ 1 / 100) (hγ0 : 0 ≤ γ)
    (hγ1 : γ ≤ 1 / 100) (hK0 : 0 ≤ K) (hKβ : K * β ≤ 1 / 100)
    (hs : s ≤ K * β ^ 3 * (1 + γ) * c) (hW : W * β ^ 2 = T) (hTc : T * c ^ 2 ≤ 6 * opt)
    (hS : S0 * c ≤ 6 * opt) :
    2 * (c * (s * W) + s * S0) + 2 * (s * (s * W)) ≤ 36 * K * β * opt := by
  have hW0 : 0 ≤ W := by
    have : 0 < β ^ 2 := by positivity
    by_contra h; push Not at h; nlinarith
  -- s * W ≤ K β (1+γ) c T
  have h1 : s * W ≤ K * β * (1 + γ) * c * T := by
    have hb2 : 0 < β ^ 2 := by positivity
    have : s * W * β ^ 2 ≤ K * β * (1 + γ) * c * T * β ^ 2 := by
      have : s * W * β ^ 2 = s * T := by rw [mul_assoc, hW]
      rw [this]
      have : K * β * (1 + γ) * c * T * β ^ 2 = (K * β ^ 3 * (1 + γ) * c) * T := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hs hT0
    exact le_of_mul_le_mul_right this hb2
  have hX1 : c * (s * W) ≤ K * β * (1 + γ) * (6 * opt) := by
    calc c * (s * W) ≤ c * (K * β * (1 + γ) * c * T) := mul_le_mul_of_nonneg_left h1 hc.le
      _ = K * β * (1 + γ) * (T * c ^ 2) := by ring
      _ ≤ K * β * (1 + γ) * (6 * opt) := mul_le_mul_of_nonneg_left hTc (by positivity)
  have hX2 : s * S0 ≤ K * β ^ 3 * (1 + γ) * (6 * opt) := by
    calc s * S0 ≤ (K * β ^ 3 * (1 + γ) * c) * S0 := mul_le_mul_of_nonneg_right hs hS0
      _ = K * β ^ 3 * (1 + γ) * (S0 * c) := by ring
      _ ≤ K * β ^ 3 * (1 + γ) * (6 * opt) := mul_le_mul_of_nonneg_left hS (by positivity)
  have hX3 : s * (s * W) ≤ K * β ^ 3 * (1 + γ) * (K * β * (1 + γ)) * (6 * opt) := by
    calc s * (s * W) ≤ (K * β ^ 3 * (1 + γ) * c) * (K * β * (1 + γ) * c * T) :=
          mul_le_mul hs h1 (by positivity) (by positivity)
      _ = K * β ^ 3 * (1 + γ) * (K * β * (1 + γ)) * (T * c ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hTc (by positivity)
  -- combine
  have hKβopt : 0 ≤ K * β * opt := by positivity
  have hb2 : β ^ 2 ≤ 1 / 10000 := by nlinarith
  have e3 : K * β ^ 3 * (1 + γ) * (6 * opt) = (K * β * opt) * (6 * (1 + γ) * β ^ 2) := by ring
  have e4 : K * β ^ 3 * (1 + γ) * (K * β * (1 + γ)) * (6 * opt) =
      (K * β * opt) * (6 * (1 + γ) ^ 2 * β ^ 2 * (K * β)) := by ring
  have e1 : K * β * (1 + γ) * (6 * opt) = (K * β * opt) * (6 * (1 + γ)) := by ring
  rw [e3] at hX2; rw [e4] at hX3; rw [e1] at hX1
  have hq2 : 6 * (1 + γ) * β ^ 2 ≤ 1 := by nlinarith
  have hq3 : 6 * (1 + γ) ^ 2 * β ^ 2 * (K * β) ≤ 1 := by
    have : (1 + γ) ^ 2 ≤ 2 := by nlinarith
    have : 6 * (1 + γ) ^ 2 * β ^ 2 ≤ 1 := by nlinarith
    have hKb0 : 0 ≤ K * β := by positivity
    nlinarith
  have hq1 : 6 * (1 + γ) ≤ 7 := by linarith
  have := mul_le_mul_of_nonneg_left hq1 hKβopt
  have := mul_le_mul_of_nonneg_left hq2 hKβopt
  have := mul_le_mul_of_nonneg_left hq3 hKβopt
  nlinarith

end MinSumFPT.L13Aux


open MinSumFPT MinSumFPT.L13Aux Finset in
theorem solution :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 1 ≤ c₁ ∧
      ∀ (n k : ℕ) (d : Fin n → Fin n → ℝ) (σ : Fin n → Fin k) (ε γ β : ℝ)
        (E : Estimates n k) (g : Fin n → Fin k),
        MinSumClust.IsPseudometric d → Function.Surjective σ → labCost d σ = optCost d k →
        0 < ε → ε < 1 → 0 < β → β ≤ c₀ * (ε / k) ^ c₁ → 0 < γ → γ ≤ c₀ * (ε / k) ^ c₁ →
        Hyp1 d σ ε 5 γ E → IsRedirection d ε γ β E σ g →
        ∀ i : Fin k,
          MinSumClust.cost d (clusterOf (labD d ε γ β E σ g) i) ≤
              MinSumClust.cost d (clusterOf σ i) + 36 * ((k : ℝ) - 1) * β * optCost d k ∧
            MinSumClust.cost d
                ((Finset.univ \ farSet d ε γ β E i) ∩ clusterOf (labD d ε γ β E σ g) i) ≤
              MinSumClust.cost d ((Finset.univ \ farSet d ε γ β E i) ∩ clusterOf σ i) +
                36 * ((k : ℝ) - 1) * β * optCost d k := by
  refine ⟨1 / 100, 1, by norm_num, by norm_num, le_rfl, ?_⟩
  intro n k d σ ε γ β E g hd hsurj hopt hε0 hε1 hβ0 hβ hγ0 hγ hH hg i
  classical
  simp only [Real.rpow_one] at hβ hγ
  have hd0 : ∀ i j, 0 ≤ d i j := hd.2.1
  have hds : ∀ i j, d i j = d j i := hd.2.2.1
  have hdt : ∀ i j l, d i l ≤ d i j + d j l := hd.2.2.2
  have hkN : 0 < k := Fin.pos i
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hkN
  have hk0 : (0:ℝ) < k := by linarith
  have hεk : ε / k ≤ 1 := by rw [div_le_one hk0]; linarith
  have hεk0 : 0 ≤ ε / k := by positivity
  have hβ1 : β ≤ 1 / 100 := by nlinarith
  have hγ1 : γ ≤ 1 / 100 := by nlinarith
  have hKβ : ((k:ℝ) - 1) * β ≤ 1 / 100 := by
    have : (k:ℝ) * β ≤ ε / 100 := by
      calc (k:ℝ) * β ≤ k * (1 / 100 * (ε / k)) := mul_le_mul_of_nonneg_left hβ hk0.le
        _ = ε / 100 := by field_simp
    nlinarith
  set OPT := optCost d k with hOPT
  have hOPT0 : 0 ≤ OPT := by
    rw [← hopt]; unfold labCost; exact sum_nonneg fun j _ => cost_nonneg d hd0 _
  set C := clusterOf σ with hC
  have hCne : ∀ j, (C j).Nonempty := clusterOf_nonempty σ hsurj
  have hCD : ∀ j, ClusterData ((C j).card) (E.chat j) OPT E.optHat
      (MinSumClust.cost d (C j)) (E.deltaHat j) γ ε k := by
    intro j
    obtain ⟨⟨-, hch, hΔ⟩, hoh⟩ := (hH.1 j), hH.2
    rw [Delta_eq d hd _ (hCne j)] at hΔ
    exact { hc := by exact_mod_cast (hCne j).card_pos
            hch1 := hch.1, hch2 := hch.2, hopt0 := hOPT0, hopt1 := hoh.1, hopt2 := hoh.2
            hcost0 := cost_nonneg d hd0 _
            hcost := by rw [← hopt]; exact cost_cluster_le_lab d hd0 σ j
            hΔ := hΔ }
  obtain ⟨T, hTdef⟩ : ∃ T : Fin k → ℝ, T = fun j => dblHat ε γ E j := ⟨_, rfl⟩
  have hTd : ∀ j, dblHat ε γ E j = T j := fun j => by rw [hTdef]
  have hTeq : ∀ j, T j = ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat j ^ 2)) +
      5 * E.deltaHat j := fun j => by rw [← hTd]; rfl
  have hc0 : ∀ j, (0:ℝ) < (C j).card := fun j => by exact_mod_cast (hCne j).card_pos
  have hch0 : ∀ j, 0 < E.chat j := fun j => lt_of_lt_of_le (hc0 j) (hCD j).hch1
  have hT0 : ∀ j, 0 ≤ T j := by
    intro j; rw [hTeq]
    have := (hCD j).Δh_nonneg hγ0.le
    have : 0 ≤ E.optHat := le_trans hOPT0 (hCD j).hopt1
    have := hch0 j
    positivity
  have hβinv : 1 ≤ β⁻¹ := by rw [le_inv_comm₀ (by norm_num) hβ0]; simp; linarith
  have hnotboth : ∀ j p, p ∈ farSet d ε γ β E j → p ∉ clsSet d ε γ β E j := by
    intro j p hf hc
    rw [mem_farSet d hd] at hf; rw [mem_clsSet d hd] at hc
    have : β⁻¹ ^ 2 ≤ β⁻¹ ^ 7 := pow_le_pow_right₀ hβinv (by norm_num)
    have := mul_le_mul_of_nonneg_right this (hT0 j)
    rw [hTd] at hf hc
    linarith
  -- the averaged distance bound from Hyp1
  have hcenter : ∀ j, ((C j).card : ℝ) * ∑ x ∈ C j, d x (E.muHat j) ≤
      ε / 20 * (OPT / k) + 5 * MinSumClust.cost d (C j) := by
    intro j
    have h := (hH.1 j).1
    unfold IsApproxCenter at h
    simp only [MinSumFPT.IsoAux.transNorm_pair d hd] at h
    calc _ ≤ _ := h
      _ = _ := by rw [hOPT, hC]; norm_num
  set S := univ.filter (fun p => IsSource d ε γ β E σ p ∧ g p = i) with hSdef
  have hDsub : clusterOf (labD d ε γ β E σ g) i ⊆ C i ∪ S := by
    intro x hx
    simp only [clusterOf, mem_filter, mem_univ, true_and] at hx
    by_cases hs : IsSource d ε γ β E σ x
    · simp only [labD, hs, if_true] at hx
      exact mem_union_right _ (by simp [hSdef, hs, hx])
    · simp only [labD, hs, if_false] at hx
      exact mem_union_left _ (by simp [hC, clusterOf, hx])
  -- generic bound for subsets of C i, once S is controlled
  have hextra0 : 0 ≤ 36 * ((k:ℝ) - 1) * β * OPT := by
    have : 0 ≤ (k:ℝ) - 1 := by linarith
    positivity
  by_cases hSe : S = ∅
  · rw [hSe, union_empty] at hDsub
    constructor
    · linarith [cost_mono d hd0 hDsub]
    · have : (univ \ farSet d ε γ β E i) ∩ clusterOf (labD d ε γ β E σ g) i ⊆
          (univ \ farSet d ε γ β E i) ∩ C i := inter_subset_inter_left hDsub
      linarith [cost_mono d hd0 this]
  obtain ⟨p0, hp0⟩ := nonempty_iff_ne_empty.mpr hSe
  have hSprop : ∀ p ∈ S, IsSource d ε γ β E σ p ∧ g p = i := by
    intro p hp; simpa [hSdef] using hp
  have hScls : ∀ p ∈ S, p ∈ clsSet d ε γ β E i := by
    intro p hp
    obtain ⟨hs, hgi⟩ := hSprop p hp
    have := (hg p hs).2; rwa [hgi] at this
  have hSdist : ∀ p ∈ S, d p (E.muHat i) ≤ β⁻¹ ^ 2 * T i := by
    intro p hp
    have := (mem_clsSet d hd ε γ β E i p).mp (hScls p hp)
    rw [hTd] at this
    exact this.le
  -- positivity of OPT and thresholds
  have hTi_pos : 0 < T i := by
    have h1 := (mem_clsSet d hd ε γ β E i p0).mp (hScls p0 hp0)
    rw [hTd] at h1
    have h2 := hd0 p0 (E.muHat i)
    have : 0 < β⁻¹ ^ 2 * T i := lt_of_le_of_lt h2 h1
    exact pos_of_mul_pos_right this (by positivity)
  have hTle : ∀ j, T j ≤ 6 * (OPT / ((C j).card : ℝ) ^ 2) := fun j => by
    rw [hTeq]; exact (hCD j).thr_le hγ0.le hγ1 hε0.le hε1.le hk1
  have hOPTpos : 0 < OPT := by
    have h0 := hTle i
    by_contra h; push Not at h
    have : OPT = 0 := le_antisymm h hOPT0
    rw [this, zero_div, mul_zero] at h0; linarith
  have hTpos : ∀ j, 0 < T j := by
    intro j; rw [hTeq]
    have := (hCD j).Δh_nonneg hγ0.le
    have : 0 < E.optHat := lt_of_lt_of_le hOPTpos (hCD j).hopt1
    have := hch0 j
    positivity
  -- Claim 12
  have hclaim12 : ∀ j, (((C j) ∩ farSet d ε γ β E j).card : ℝ) ≤ β ^ 7 * (C j).card := by
    intro j
    have hsum : ∑ x ∈ C j, d x (E.muHat j) ≤ ((C j).card : ℝ) * T j := by
      have h1 := hcenter j
      have h2 := (hCD j).thr_ge hγ0.le hε0.le hk1
      rw [← hTeq] at h2
      have hc := hc0 j
      have : ∑ x ∈ C j, d x (E.muHat j) ≤
          (ε / 20 * (OPT / k) + 5 * MinSumClust.cost d (C j)) / (C j).card := by
        rw [le_div_iff₀ hc]; linarith
      calc _ ≤ _ := this
        _ = ((C j).card : ℝ) * ((ε / 20 * (OPT / k) + 5 * MinSumClust.cost d (C j)) /
              ((C j).card : ℝ) ^ 2) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc.le
    have hm := markov_card d hd0 (C j) (E.muHat j) (T j) (β⁻¹ ^ 7) (hTpos j) hsum
    have hfeq : (C j).filter (fun x => β⁻¹ ^ 7 * T j ≤ d x (E.muHat j)) =
        C j ∩ farSet d ε γ β E j := by
      ext x; simp only [mem_filter, mem_inter, mem_farSet d hd, hTd]
    rw [hfeq] at hm
    have hb7 : 0 < β ^ 7 := by positivity
    have := mul_le_mul_of_nonneg_left hm hb7.le
    rw [show β ^ 7 * ((((C j) ∩ farSet d ε γ β E j).card : ℝ) * β⁻¹ ^ 7) =
      (((C j) ∩ farSet d ε γ β E j).card : ℝ) by field_simp] at this
    exact this
  -- size of S
  set F := (univ.erase i).filter (fun j => E.chat j ≤ β⁻¹ ^ 4 * E.chat i) with hF
  have hSsub : S ⊆ F.biUnion (fun j => C j ∩ farSet d ε γ β E j) := by
    intro p hp
    obtain ⟨hs, hgi⟩ := hSprop p hp
    have hred := hg p hs
    rw [hgi] at hred
    rw [mem_biUnion]
    refine ⟨σ p, ?_, ?_⟩
    · simp only [hF, mem_filter, mem_erase, mem_univ, and_true]
      refine ⟨?_, hred.1⟩
      intro he
      exact hnotboth i p (he ▸ hs.1) hred.2
    · rw [mem_inter]; exact ⟨by simp [hC, clusterOf], hs.1⟩
  have hFcard : (F.card : ℝ) ≤ (k:ℝ) - 1 := by
    have : F.card ≤ (univ.erase i).card := card_filter_le _ _
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    have h' : ((F.card : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at h'; simpa using h'
  have hScard : (S.card : ℝ) ≤ ((k:ℝ) - 1) * β ^ 3 * (1 + γ) * (C i).card := by
    have h1 : (S.card : ℝ) ≤ ∑ j ∈ F, (((C j) ∩ farSet d ε γ β E j).card : ℝ) := by
      have := (card_le_card hSsub).trans card_biUnion_le
      exact_mod_cast this
    have h2 : ∀ j ∈ F, (((C j) ∩ farSet d ε γ β E j).card : ℝ) ≤ β ^ 3 * E.chat i := by
      intro j hj
      have hjF : E.chat j ≤ β⁻¹ ^ 4 * E.chat i := (mem_filter.mp hj).2
      calc _ ≤ β ^ 7 * (C j).card := hclaim12 j
        _ ≤ β ^ 7 * E.chat j := mul_le_mul_of_nonneg_left (hCD j).hch1 (by positivity)
        _ ≤ β ^ 7 * (β⁻¹ ^ 4 * E.chat i) := mul_le_mul_of_nonneg_left hjF (by positivity)
        _ = β ^ 3 * E.chat i := by field_simp
    have h3 : ∑ j ∈ F, (((C j) ∩ farSet d ε γ β E j).card : ℝ) ≤ F.card * (β ^ 3 * E.chat i) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h2
    have h4 : (F.card : ℝ) * (β ^ 3 * E.chat i) ≤ ((k:ℝ) - 1) * (β ^ 3 * ((1 + γ) * (C i).card)) :=
      mul_le_mul hFcard (mul_le_mul_of_nonneg_left (hCD i).hch2 (by positivity))
        (mul_nonneg (by positivity) (hch0 i).le) (by linarith)
    nlinarith
  -- the sum of distances of C i to its approximate center
  have hS0 : (∑ q ∈ C i, d q (E.muHat i)) * (C i).card ≤ 6 * OPT := by
    have h1 := hcenter i
    have h2 := (hCD i).hcost
    have : ε / 20 * (OPT / k) ≤ OPT := by
      have : OPT / k ≤ OPT := div_le_self hOPT0 hk1
      have : ε / 20 ≤ 1 := by linarith
      nlinarith [div_nonneg hOPT0 hk0.le]
    linarith
  have hTc : T i * ((C i).card : ℝ) ^ 2 ≤ 6 * OPT := by
    have := hTle i
    have hc2 : (0:ℝ) < ((C i).card : ℝ) ^ 2 := by have := hc0 i; positivity
    calc T i * ((C i).card : ℝ) ^ 2 ≤ 6 * (OPT / ((C i).card : ℝ) ^ 2) * ((C i).card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right this hc2.le
      _ = 6 * OPT := by field_simp
  -- generic bound
  have hgen : ∀ A ⊆ C i, MinSumClust.cost d (A ∪ S) ≤
      MinSumClust.cost d A + 36 * ((k:ℝ) - 1) * β * OPT := by
    intro A hA
    have hu := cost_union_le d hd0 hds A S
    have hcr := cross_le d hds hdt A S (E.muHat i)
    have hst := cost_le_star d hds hdt S (E.muHat i)
    set W := β⁻¹ ^ 2 * T i with hW
    have hSW : ∑ p ∈ S, d p (E.muHat i) ≤ S.card * W := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hSdist
    have hAc : (A.card : ℝ) ≤ (C i).card := by exact_mod_cast card_le_card hA
    have hAS : ∑ q ∈ A, d q (E.muHat i) ≤ ∑ q ∈ C i, d q (E.muHat i) :=
      sum_le_sum_of_subset_of_nonneg hA fun q _ _ => hd0 q _
    have hW0 : 0 ≤ W := by have := hT0 i; positivity
    have hWb : W * β ^ 2 = T i := by
      rw [hW, inv_pow, mul_comm (β ^ 2)⁻¹ (T i), mul_assoc, inv_mul_cancel₀ (by positivity),
        mul_one]
    have hsW0 : 0 ≤ ∑ p ∈ S, d p (E.muHat i) := sum_nonneg fun p _ => hd0 p _
    have hcr' : ∑ p ∈ S, ∑ q ∈ A, d p q ≤
        ((C i).card : ℝ) * (S.card * W) + S.card * ∑ q ∈ C i, d q (E.muHat i) := by
      have e1 : (A.card : ℝ) * ∑ p ∈ S, d p (E.muHat i) ≤ ((C i).card : ℝ) * (S.card * W) :=
        mul_le_mul hAc hSW hsW0 (hc0 i).le
      have e2 : (S.card : ℝ) * ∑ q ∈ A, d q (E.muHat i) ≤
          S.card * ∑ q ∈ C i, d q (E.muHat i) := mul_le_mul_of_nonneg_left hAS (Nat.cast_nonneg _)
      linarith
    have hst' : MinSumClust.cost d S ≤ 2 * (S.card * (S.card * W)) := by
      have := mul_le_mul_of_nonneg_left hSW (by have := (Nat.cast_nonneg S.card : (0:ℝ) ≤ S.card); linarith : (0:ℝ) ≤ 2 * S.card)
      linarith
    have hfin := final_arith (S.card) ((C i).card) (T i) W (∑ q ∈ C i, d q (E.muHat i)) OPT β γ
      ((k:ℝ) - 1) (Nat.cast_nonneg _) (hc0 i) (hT0 i) (sum_nonneg fun q _ => hd0 q _) hOPT0 hβ0 hβ1
      hγ0.le hγ1 (by linarith) hKβ hScard hWb hTc hS0
    linarith
  constructor
  · have h1 := cost_mono d hd0 hDsub
    have h2 := hgen (C i) subset_rfl
    linarith
  · have hsub : (univ \ farSet d ε γ β E i) ∩ clusterOf (labD d ε γ β E σ g) i ⊆
        ((univ \ farSet d ε γ β E i) ∩ C i) ∪ S := by
      intro x hx
      rw [mem_inter] at hx
      rcases mem_union.mp (hDsub hx.2) with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hx.1, h⟩)
      · exact mem_union_right _ h
    have h1 := cost_mono d hd0 hsub
    have h2 := hgen ((univ \ farSet d ε γ β E i) ∩ C i) inter_subset_right
    linarith

