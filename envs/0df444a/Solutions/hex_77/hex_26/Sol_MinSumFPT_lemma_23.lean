-- Prove2me | solution 1 for MinSumFPT.lemma_23
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:59:16.812135+00:00
-- url     : https://prove2.me/submissions/a66f379c-c499-40c7-b75f-876f8070aed9

import Mathlib
import Definitions.hex_20.hex_92.Def_MinSumClust_IsMetric
import Definitions.hex_97.hex_eb.Def_MinSumClust_cost
import Definitions.hex_d2.hex_07.Def_MinSumFPT_labCost
import Definitions.hex_54.hex_2b.Def_MinSumFPT_Hyp1
import Definitions.hex_ae.hex_f3.Def_MinSumFPT_conflictGraph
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



open scoped Classical

namespace MinSumFPT.L2324
open MinSumFPT

variable {n k : ℕ} (d : Fin n → Fin n → ℝ)

lemma cost_nonneg (hd : MinSumClust.IsPseudometric d) (S : Finset (Fin n)) :
    0 ≤ MinSumClust.cost d S :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hd.2.1 x y

lemma labCost_nonneg (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k) :
    0 ≤ labCost d σ :=
  Finset.sum_nonneg fun i _ => cost_nonneg d hd _

lemma optCost_nonneg (hd : MinSumClust.IsPseudometric d) [Nonempty (Fin k)] :
    0 ≤ optCost d k :=
  le_ciInf fun σ => labCost_nonneg d hd σ

lemma cost_le_labCost (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k) (i : Fin k) :
    MinSumClust.cost d (clusterOf σ i) ≤ labCost d σ :=
  Finset.single_le_sum (f := fun j => MinSumClust.cost d (clusterOf σ j))
    (fun j _ => cost_nonneg d hd _) (Finset.mem_univ i)

lemma cost_add_le_labCost (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k) (i j : Fin k)
    (hij : i ≠ j) :
    MinSumClust.cost d (clusterOf σ i) + MinSumClust.cost d (clusterOf σ j) ≤ labCost d σ := by
  unfold labCost
  have : ∑ l ∈ ({i, j} : Finset (Fin k)), MinSumClust.cost d (clusterOf σ l) ≤
      ∑ l, MinSumClust.cost d (clusterOf σ l) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun l _ _ => cost_nonneg d hd _)
  rwa [Finset.sum_pair hij] at this

lemma card_pos_of_surj {σ : Fin n → Fin k} (hσ : Function.Surjective σ) (i : Fin k) :
    0 < (clusterOf σ i).card := by
  obtain ⟨x, hx⟩ := hσ i
  exact Finset.card_pos.mpr ⟨x, by simp [clusterOf, hx]⟩

lemma Delta_mul_sq (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) (hC : C.Nonempty) :
    Delta d C * (C.card : ℝ) ^ 2 = MinSumClust.cost d C := by
  have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  unfold Delta
  simp only [MinSumFPT.IsoAux.transNorm_centroid d hd C hC, ← Finset.mul_sum]
  unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
  field_simp

/-- `Δ̂ ⋅ |C|² ≤ (1+γ)(cost(C) + γ ⋅ OPT/k)`. -/
lemma deltaHat_mul_sq (hd : MinSumClust.IsPseudometric d) (C : Finset (Fin n)) (hC : C.Nonempty)
    (γ opt Δh : ℝ) (hγ : 0 ≤ γ) (hopt : 0 ≤ opt) (hk : 0 < k)
    (h : ApproxDelta γ k opt (C.card : ℝ) Δh (Delta d C)) :
    0 ≤ Δh ∧ Δh * (C.card : ℝ) ^ 2 ≤ (1 + γ) * (MinSumClust.cost d C + γ * opt / k) := by
  have hc : (0:ℝ) < (C.card : ℝ) ^ 2 := by have := hC.card_pos; positivity
  have hD := Delta_mul_sq d hd C hC
  have hcost := cost_nonneg d hd C
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hDn : 0 ≤ Delta d C := by
    by_contra hneg; push Not at hneg; nlinarith
  have hgo : 0 ≤ γ * opt / k := by positivity
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
  · refine ⟨hDn.trans h1, ?_⟩
    calc Δh * (C.card:ℝ)^2 ≤ (1 + γ) * Delta d C * (C.card:ℝ)^2 :=
          mul_le_mul_of_nonneg_right h2 hc.le
      _ = (1 + γ) * MinSumClust.cost d C := by rw [mul_assoc, hD]
      _ ≤ _ := by nlinarith
  · have hq : γ * (opt / (k * (C.card:ℝ) ^ 2)) * (C.card:ℝ)^2 = γ * opt / k := by
      field_simp
    refine ⟨le_trans (by positivity) h2, ?_⟩
    calc Δh * (C.card:ℝ)^2 ≤ (1 + γ) * γ * (opt / (k * (C.card:ℝ) ^ 2)) * (C.card:ℝ)^2 :=
          mul_le_mul_of_nonneg_right h3 hc.le
      _ = (1 + γ) * (γ * opt / k) := by rw [mul_assoc (1+γ), mul_assoc (1+γ), hq]
      _ ≤ _ := by nlinarith

/-- bound on `Δ̂̂_i` in terms of `|C_i|`. -/
lemma dblHat_mul_card_sq (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k)
    (hσ : Function.Surjective σ) (ε γ : ℝ) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (E : Estimates n k)
    (hH : Hyp1 d σ ε 5 γ E) (i : Fin k) :
    dblHat ε γ E i * ((clusterOf σ i).card : ℝ) ^ 2 ≤
      ε * (1 + γ) ^ 3 / 20 * (optCost d k / k) +
        5 * ((1 + γ) * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) := by
  have : Nonempty (Fin k) := ⟨i⟩
  have hk : 0 < k := Fin.pos i
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨hHi, hopt1, hopt2⟩ := And.intro (hH.1 i) hH.2
  obtain ⟨-, ⟨hc1, hc2⟩, hΔ⟩ := hHi
  have hopt := optCost_nonneg d hd (k := k)
  have hCne : (clusterOf σ i).Nonempty := Finset.card_pos.mp (card_pos_of_surj hσ i)
  set c : ℝ := ((clusterOf σ i).card : ℝ)
  have hcpos : 0 < c := by simp only [c]; exact_mod_cast hCne.card_pos
  have hch : 0 < E.chat i := lt_of_lt_of_le hcpos hc1
  obtain ⟨-, hΔ2⟩ := deltaHat_mul_sq d hd _ hCne γ (optCost d k) (E.deltaHat i) hγ hopt hk hΔ
  unfold dblHat farThreshold
  have hratio : E.optHat / (k * E.chat i ^ 2) * c ^ 2 ≤ (1 + γ) * (optCost d k / k) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h1 : c ^ 2 ≤ E.chat i ^ 2 := pow_le_pow_left₀ hcpos.le hc1 2
    have hoh : 0 ≤ E.optHat := hopt.trans hopt1
    have : E.optHat * c ^ 2 ≤ (1 + γ) * optCost d k * E.chat i ^ 2 := by
      calc E.optHat * c^2 ≤ (1 + γ) * optCost d k * c ^ 2 :=
            mul_le_mul_of_nonneg_right hopt2 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    calc E.optHat * c ^ 2 ≤ (1 + γ) * optCost d k * E.chat i ^ 2 := this
      _ = (1 + γ) * (optCost d k / k) * (k * E.chat i ^ 2) := by field_simp
  have e1 : ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) * c ^ 2
      ≤ ε * (1 + γ) ^ 2 / 20 * ((1 + γ) * (optCost d k / k)) := by
    rw [mul_assoc]; norm_num
    exact mul_le_mul_of_nonneg_left hratio (by positivity)
  calc (ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) + 5 * E.deltaHat i) * c ^ 2
      = ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) * c ^ 2
          + 5 * (E.deltaHat i * c ^ 2) := by ring
    _ ≤ ε * (1 + γ) ^ 2 / 20 * ((1 + γ) * (optCost d k / k)) +
          5 * ((1 + γ) * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) := by
        gcongr
    _ = _ := by ring

/-- bound on `Δ̂̂_i` in terms of `|Ĉ_i|`. -/
lemma dblHat_mul_chat_sq (hd : MinSumClust.IsPseudometric d) (σ : Fin n → Fin k)
    (hσ : Function.Surjective σ) (ε γ : ℝ) (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (E : Estimates n k)
    (hH : Hyp1 d σ ε 5 γ E) (i : Fin k) :
    dblHat ε γ E i * (E.chat i) ^ 2 ≤
      ε * (1 + γ) ^ 2 / 20 * (E.optHat / k) +
        5 * ((1 + γ) ^ 3 * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) := by
  have : Nonempty (Fin k) := ⟨i⟩
  have hk : 0 < k := Fin.pos i
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, ⟨hc1, hc2⟩, hΔ⟩ := hH.1 i
  have hopt := optCost_nonneg d hd (k := k)
  have hCne : (clusterOf σ i).Nonempty := Finset.card_pos.mp (card_pos_of_surj hσ i)
  set c : ℝ := ((clusterOf σ i).card : ℝ)
  have hcpos : 0 < c := by simp only [c]; exact_mod_cast hCne.card_pos
  have hch : 0 < E.chat i := lt_of_lt_of_le hcpos hc1
  obtain ⟨hΔ0, hΔ2⟩ := deltaHat_mul_sq d hd _ hCne γ (optCost d k) (E.deltaHat i) hγ hopt hk hΔ
  have hsq : E.chat i ^ 2 ≤ (1 + γ) ^ 2 * c ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hch.le hc2 2
  have hD2 : E.deltaHat i * E.chat i ^ 2 ≤
      (1 + γ) ^ 3 * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k) := by
    calc E.deltaHat i * E.chat i ^ 2 ≤ E.deltaHat i * ((1 + γ) ^ 2 * c ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hΔ0
      _ = (1 + γ) ^ 2 * (E.deltaHat i * c ^ 2) := by ring
      _ ≤ (1 + γ) ^ 2 * ((1 + γ) * (MinSumClust.cost d (clusterOf σ i) + γ * optCost d k / k)) :=
          mul_le_mul_of_nonneg_left hΔ2 (by positivity)
      _ = _ := by ring
  unfold dblHat farThreshold
  have e1 : E.optHat / (k * E.chat i ^ 2) * E.chat i ^ 2 = E.optHat / k := by field_simp
  calc (ε * (1 + γ) ^ 2 / (4 * 5) * (E.optHat / (k * E.chat i ^ 2)) + 5 * E.deltaHat i)
        * E.chat i ^ 2
      = ε * (1 + γ) ^ 2 / 20 * (E.optHat / (k * E.chat i ^ 2) * E.chat i ^ 2)
          + 5 * (E.deltaHat i * E.chat i ^ 2) := by ring
    _ ≤ _ := by rw [e1]; gcongr

end MinSumFPT.L2324



namespace MinSumFPT.L2324

lemma arith23 (k ε γ β X O : ℝ) (hk : 1 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β)
    (hβ : β ≤ ε / (1000 * k)) (hγ0 : 0 < γ) (hγ : γ ≤ ε / (1000 * k)) (hX : 0 ≤ X) (hO : 0 ≤ O) :
    2 * (k * β * (1 + γ) * (ε / (4 * 5) * (O / k) + 5 * X) +
        γ⁻¹ * (k * β * (1 + γ)) *
          (ε * (1 + γ) ^ 3 / 20 * (O / k) + 5 * ((1 + γ) * (X + γ * O / k)))) +
      2 * γ⁻¹ * (k * β * (1 + γ)) ^ 2 *
          (ε * (1 + γ) ^ 3 / 20 * (O / k) + 5 * ((1 + γ) * (X + γ * O / k)))
      ≤ 25 * k ^ 2 * β * γ⁻¹ * (X + ε / (100 * k) * O) := by
  have hk0 : 0 < k := by linarith
  set t := k * β with ht
  set e1 := ε / k with he1
  set e2 := γ / k with he2
  have ht0 : 0 < t := by positivity
  have hkb : t ≤ 1 / 1000 := by
    rw [ht]; have := mul_le_mul_of_nonneg_left hβ hk0.le
    calc k * β ≤ k * (ε / (1000 * k)) := this
      _ = ε / 1000 := by field_simp
      _ ≤ 1 / 1000 := by linarith
  have hγs : γ ≤ 1 / 1000 := by
    calc γ ≤ ε / (1000 * k) := hγ
      _ ≤ ε / 1000 := by
          apply div_le_div_of_nonneg_left hε0.le (by norm_num); nlinarith
      _ ≤ 1 / 1000 := by linarith
  have he1le : e1 ≤ ε := by rw [he1, div_le_iff₀ hk0]; nlinarith
  have he10 : 0 ≤ e1 := by positivity
  have he20 : 0 ≤ e2 := by positivity
  have he2le : e2 ≤ ε / 1000 := by
    rw [he2, div_le_iff₀ hk0]
    calc γ ≤ ε / (1000 * k) := hγ
      _ ≤ ε / 1000 := by
          apply div_le_div_of_nonneg_left hε0.le (by norm_num); nlinarith
      _ ≤ ε / 1000 * k := by nlinarith
  set P := 10 * γ * (1 + γ) + 10 * (1 + γ) ^ 2 + 10 * t * (1 + γ) ^ 3 with hP
  set Q := γ * (1 + γ) * e1 / 10 + 2 * (1 + γ) * ((1 + γ) ^ 3 * e1 / 20 + 5 * (1 + γ) * e2) +
    2 * t * (1 + γ) ^ 2 * ((1 + γ) ^ 3 * e1 / 20 + 5 * (1 + γ) * e2) with hQ
  have hL : 2 * (k * β * (1 + γ) * (ε / (4 * 5) * (O / k) + 5 * X) +
        γ⁻¹ * (k * β * (1 + γ)) *
          (ε * (1 + γ) ^ 3 / 20 * (O / k) + 5 * ((1 + γ) * (X + γ * O / k)))) +
      2 * γ⁻¹ * (k * β * (1 + γ)) ^ 2 *
          (ε * (1 + γ) ^ 3 / 20 * (O / k) + 5 * ((1 + γ) * (X + γ * O / k)))
      = t * γ⁻¹ * (X * P + O * Q) := by
    rw [hP, hQ, ht, he1, he2]; field_simp; ring
  have hR : 25 * k ^ 2 * β * γ⁻¹ * (X + ε / (100 * k) * O) = t * γ⁻¹ * (X * (25 * k) + O * (ε / 4)) := by
    rw [ht]; field_simp; ring
  rw [hL, hR]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hPle : P ≤ 25 * k := by
    have : P ≤ 10 * (1/1000) * (1 + 1/1000) + 10 * (1 + 1/1000) ^ 2 + 10 * (1/1000) * (1 + 1/1000) ^ 3 := by
      rw [hP]; gcongr
    nlinarith
  have hQle : Q ≤ ε / 4 := by
    have : Q ≤ (1/1000) * (1 + 1/1000) * ε / 10 +
        2 * (1 + 1/1000) * ((1 + 1/1000) ^ 3 * ε / 20 + 5 * (1 + 1/1000) * (ε / 1000)) +
        2 * (1/1000) * (1 + 1/1000) ^ 2 * ((1 + 1/1000) ^ 3 * ε / 20 + 5 * (1 + 1/1000) * (ε / 1000)) := by
      rw [hQ]; gcongr
    nlinarith
  have := mul_le_mul_of_nonneg_left hPle hX
  have := mul_le_mul_of_nonneg_left hQle hO
  linarith

end MinSumFPT.L2324



open scoped Classical

namespace MinSumFPT.L2324
open MinSumFPT

lemma cost_union_disj {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : MinSumClust.IsPseudometric d)
    (A B : Finset (Fin n)) (h : Disjoint A B) :
    MinSumClust.cost d (A ∪ B) = MinSumClust.cost d A +
      2 * ∑ p ∈ A, ∑ q ∈ B, d p q + MinSumClust.cost d B := by
  unfold MinSumClust.cost MinSumClust.distSet MinSumClust.dist1
  rw [Finset.sum_union h]
  simp only [Finset.sum_union h, Finset.sum_add_distrib]
  have : ∑ x ∈ B, ∑ y ∈ A, d x y = ∑ p ∈ A, ∑ q ∈ B, d p q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => hd.2.2.1 q p
  rw [this]; ring

theorem lemma23_core {n k : ℕ} (d : Fin n → Fin n → ℝ) (σ : Fin n → Fin k) (ε γ β : ℝ)
    (E : Estimates n k)
    (hd : MinSumClust.IsPseudometric d) (hσ : Function.Surjective σ)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hβ0 : 0 < β) (hβ : β ≤ ε / (1000 * k)) (hγ0 : 0 < γ)
    (hγ : γ ≤ ε / (1000 * k)) (hH : Hyp1 d σ ε 5 γ E) (i : Fin k) :
    MinSumClust.cost d (clusterOf σ i ∪ (closeSet d ε γ E i ∩
        (Finset.univ.filter (fun j => E.chat j < β * E.chat i)).biUnion
          (fun j => clusterOf σ j ∩ closeSet d ε γ E j))) ≤
      MinSumClust.cost d (clusterOf σ i) +
        25 * (k : ℝ) ^ 2 * β * γ⁻¹ *
          (MinSumClust.cost d (clusterOf σ i) + ε / (100 * k) * optCost d k) := by
  have : Nonempty (Fin k) := ⟨i⟩
  have hk : 0 < k := Fin.pos i
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hopt := optCost_nonneg d hd (k := k)
  set O := optCost d k with hOdef
  set C := clusterOf σ i with hCdef
  set J := Finset.univ.filter (fun j => E.chat j < β * E.chat i) with hJ
  set S := closeSet d ε γ E i ∩ J.biUnion (fun j => clusterOf σ j ∩ closeSet d ε γ E j) with hS
  set X := MinSumClust.cost d C with hX
  have hX0 : 0 ≤ X := cost_nonneg d hd C
  have hCne : C.Nonempty := Finset.card_pos.mp (card_pos_of_surj hσ i)
  set c : ℝ := (C.card : ℝ) with hc
  have hcpos : 0 < c := by simp only [c]; exact_mod_cast hCne.card_pos
  obtain ⟨hAC, ⟨hc1, hc2⟩, hΔ⟩ := hH.1 i
  obtain ⟨hoh1, hoh2⟩ := hH.2
  have hβ1 : β < 1 := by
    have : ε / (1000 * k) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
    linarith
  have hchpos : 0 < E.chat i := lt_of_lt_of_le hcpos hc1
  -- disjointness
  have hdisj : Disjoint C S := by
    rw [Finset.disjoint_left]
    intro x hxC hxS
    rw [hS, Finset.mem_inter, Finset.mem_biUnion] at hxS
    obtain ⟨-, j, hjJ, hxj⟩ := hxS
    have h1 : σ x = i := by simpa [hCdef, clusterOf] using hxC
    have h2 : σ x = j := by simpa [clusterOf] using (Finset.mem_inter.mp hxj).1
    rw [hJ, Finset.mem_filter] at hjJ
    have : j = i := h2 ▸ h1
    rw [this] at hjJ
    nlinarith [hjJ.2]
  rw [cost_union_disj d hd C S hdisj]
  -- size of S
  set s : ℝ := (S.card : ℝ) with hs
  set s0 : ℝ := k * β * (1 + γ) * c with hs0
  have hss0 : s ≤ s0 := by
    have h1 : S.card ≤ ∑ j ∈ J, (clusterOf σ j).card := by
      calc S.card ≤ (J.biUnion (fun j => clusterOf σ j ∩ closeSet d ε γ E j)).card :=
            Finset.card_le_card Finset.inter_subset_right
        _ ≤ ∑ j ∈ J, (clusterOf σ j ∩ closeSet d ε γ E j).card := Finset.card_biUnion_le
        _ ≤ ∑ j ∈ J, (clusterOf σ j).card :=
            Finset.sum_le_sum fun j _ => Finset.card_le_card Finset.inter_subset_left
    have h2 : (∑ j ∈ J, ((clusterOf σ j).card : ℝ)) ≤ ∑ j ∈ J, β * E.chat i := by
      apply Finset.sum_le_sum; intro j hj
      rw [hJ, Finset.mem_filter] at hj
      exact ((hH.1 j).2.1.1).trans hj.2.le
    have h3 : (J.card : ℝ) ≤ k := by
      have := Finset.card_le_univ J; simp at this; exact_mod_cast this
    calc s ≤ ∑ j ∈ J, ((clusterOf σ j).card : ℝ) := by simp only [s]; exact_mod_cast h1
      _ ≤ ∑ j ∈ J, β * E.chat i := h2
      _ = J.card * (β * E.chat i) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * (β * E.chat i) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ k * (β * ((1 + γ) * c)) := by gcongr
      _ = s0 := by rw [hs0]; ring
  have hs_nonneg : 0 ≤ s := by positivity
  -- approximate-center bound
  set μ := E.muHat i
  set A := ∑ p ∈ C, d p μ with hA
  have hAbound : c * A ≤ ε / (4 * 5) * (O / k) + 5 * X := by
    have := hAC
    unfold IsApproxCenter at this
    simp only [MinSumFPT.IsoAux.transNorm_pair d hd] at this
    exact this
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun p _ => hd.2.1 p μ
  -- dblHat
  set dbl := dblHat ε γ E i with hdbl
  have hΔ0 := (deltaHat_mul_sq d hd C hCne γ O (E.deltaHat i) hγ0.le hopt hk hΔ).1
  have hdbl0 : 0 ≤ dbl := by
    rw [hdbl]; unfold dblHat farThreshold
    exact add_nonneg (mul_nonneg (by positivity) (div_nonneg (hopt.trans hoh1) (by positivity)))
      (mul_nonneg (by norm_num) hΔ0)
  set Db := ε * (1 + γ) ^ 3 / 20 * (O / k) + 5 * ((1 + γ) * (X + γ * O / k)) with hDbdef
  have hDb : dbl * c ^ 2 ≤ Db := dblHat_mul_card_sq d hd σ hσ ε γ hε0.le hγ0.le E hH i
  have hclose : ∀ q ∈ S, d q μ < γ⁻¹ * dbl := by
    intro q hq
    have := (Finset.mem_inter.mp hq).1
    simpa [closeSet] using this
  -- cross term
  have hcross : ∑ p ∈ C, ∑ q ∈ S, d p q ≤ s * A + c * s * (γ⁻¹ * dbl) := by
    calc ∑ p ∈ C, ∑ q ∈ S, d p q ≤ ∑ p ∈ C, ∑ q ∈ S, (d p μ + γ⁻¹ * dbl) := by
          apply Finset.sum_le_sum; intro p _; apply Finset.sum_le_sum; intro q hq
          have h1 := hd.2.2.2 p μ q
          have h2 := hd.2.2.1 μ q
          have h3 := hclose q hq
          linarith
      _ = s * A + c * s * (γ⁻¹ * dbl) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [hA, Finset.mul_sum]; simp only [s, c]; ring
  have hcostS : MinSumClust.cost d S ≤ s ^ 2 * (2 * (γ⁻¹ * dbl)) := by
    calc MinSumClust.cost d S = ∑ p ∈ S, ∑ q ∈ S, d p q := rfl
      _ ≤ ∑ p ∈ S, ∑ q ∈ S, (2 * (γ⁻¹ * dbl)) := by
          apply Finset.sum_le_sum; intro p hp; apply Finset.sum_le_sum; intro q hq
          have h1 := hd.2.2.2 p μ q
          have h2 := hd.2.2.1 μ q
          have h3 := hclose q hq
          have h4 := hclose p hp
          linarith
      _ = s ^ 2 * (2 * (γ⁻¹ * dbl)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; simp only [s]; ring
  have hγi : 0 ≤ γ⁻¹ := by positivity
  -- combine
  have e1 : s * A ≤ k * β * (1 + γ) * (ε / (4 * 5) * (O / k) + 5 * X) := by
    calc s * A ≤ s0 * A := mul_le_mul_of_nonneg_right hss0 hA0
      _ = k * β * (1 + γ) * (c * A) := by rw [hs0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hAbound (by positivity)
  have e2 : c * s * (γ⁻¹ * dbl) ≤ γ⁻¹ * (k * β * (1 + γ)) * Db := by
    calc c * s * (γ⁻¹ * dbl) ≤ c * s0 * (γ⁻¹ * dbl) := by gcongr
      _ = γ⁻¹ * (k * β * (1 + γ)) * (dbl * c ^ 2) := by rw [hs0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDb (by positivity)
  have e3 : s ^ 2 * (2 * (γ⁻¹ * dbl)) ≤ 2 * γ⁻¹ * (k * β * (1 + γ)) ^ 2 * Db := by
    calc s ^ 2 * (2 * (γ⁻¹ * dbl)) ≤ s0 ^ 2 * (2 * (γ⁻¹ * dbl)) := by gcongr
      _ = 2 * γ⁻¹ * (k * β * (1 + γ)) ^ 2 * (dbl * c ^ 2) := by rw [hs0]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hDb (by positivity)
  have har : 2 * (k * β * (1 + γ) * (ε / (4 * 5) * (O / k) + 5 * X) +
        γ⁻¹ * (k * β * (1 + γ)) * Db) + 2 * γ⁻¹ * (k * β * (1 + γ)) ^ 2 * Db
      ≤ 25 * (k:ℝ) ^ 2 * β * γ⁻¹ * (X + ε / (100 * k) * O) :=
    arith23 (k:ℝ) ε γ β X O hk1 hε0 hε1 hβ0 hβ hγ0 hγ hX0 hopt
  have hXe : MinSumClust.cost d C = X := rfl
  rw [hXe]
  linarith

end MinSumFPT.L2324


open MinSumFPT in
theorem solution :
    ∃ c₀ c₁ : ℝ, 0 < c₀ ∧ c₀ < 1 ∧ 1 ≤ c₁ ∧
      ∀ (n k : ℕ) (d : Fin n → Fin n → ℝ) (σ : Fin n → Fin k) (ε γ β : ℝ)
        (E : Estimates n k),
        MinSumClust.IsPseudometric d → Function.Surjective σ →
        labCost d σ ≤ (1 + ε / (2 * k)) * optCost d k →
        0 < ε → ε < 1 → 0 < β → β ≤ c₀ * (ε / k) ^ c₁ → 0 < γ → γ ≤ c₀ * (ε / k) ^ c₁ →
        Hyp1 d σ ε 5 γ E →
        ∀ i : Fin k,
          MinSumClust.cost d (clusterOf σ i ∪ (closeSet d ε γ E i ∩
              (Finset.univ.filter (fun j => E.chat j < β * E.chat i)).biUnion
                (fun j => clusterOf σ j ∩ closeSet d ε γ E j))) ≤
            MinSumClust.cost d (clusterOf σ i) +
              25 * (k : ℝ) ^ 2 * β * γ⁻¹ *
                (MinSumClust.cost d (clusterOf σ i) + ε / (100 * k) * optCost d k) := by
  refine ⟨1 / 1000, 1, by norm_num, by norm_num, le_refl _, ?_⟩
  intro n k d σ ε γ β E hd hσ _ hε0 hε1 hβ0 hβ hγ0 hγ hH i
  have hconv : (1 / 1000 : ℝ) * (ε / k) ^ (1:ℝ) = ε / (1000 * k) := by
    rw [Real.rpow_one]; ring
  rw [hconv] at hβ hγ
  exact MinSumFPT.L2324.lemma23_core d σ ε γ β E hd hσ hε0 hε1 hβ0 hβ hγ0 hγ hH i

