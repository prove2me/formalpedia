-- Prove2me | solution 1 for AutobidSPPE.Supplement.theorem_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:18:40.91808+00:00
-- url     : https://prove2.me/submissions/95e2f43c-928a-45e3-bad0-6f6a121eaae2

import Mathlib
import Definitions.hex_70.hex_10.Def_AutobidSPPE_alloc
import Definitions.hex_57.hex_8d.Def_AutobidSPPE_highestOther
import Definitions.hex_e2.hex_21.Def_AutobidSPPE_Supplement_spendT
open MeasureTheory

namespace AutobidSPPE.B4
open AutobidSPPE AutobidSPPE.Supplement

lemma integral_le_of_pw {n : ℕ} {μ : Measure (Fin n → ℝ)} {f g : (Fin n → ℝ) → ℝ}
    (hg : Integrable g μ) (hg0 : ∀ v, 0 ≤ g v) (hfg : ∀ v, f v ≤ g v) :
    ∫ v, f v ∂μ ≤ ∫ v, g v ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hfg
  · rw [integral_undef hf]; exact integral_nonneg hg0

lemma posInt {n : ℕ} {i : Fin n} {μ : Measure (Fin n → ℝ)} (h : Integrable (fun v : Fin n → ℝ => v i) μ) :
    Integrable (fun v : Fin n → ℝ => max (v i) 0) μ :=
  h.sup (integrable_zero _ _ μ)

lemma pw_P {n : ℕ} {i : Fin n} (tie : TieRule n) (α : Fin n → ℝ) (hα : 0 ≤ α i) (v : Fin n → ℝ) :
    alloc tie α v i * highestOther α v i ≤ α i * max (v i) 0 := by
  unfold alloc
  split_ifs with hw
  · rw [one_mul]
    have hmem := tie.pick_mem (Finset.univ.filter fun j => ∀ k, α k * v k ≤ α j * v j)
      (by
        obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => α j * v j)
          ⟨i, Finset.mem_univ _⟩
        exact ⟨j, by simpa using fun k => hj k (Finset.mem_univ _)⟩)
    unfold winner at hw
    rw [hw] at hmem
    have hk : ∀ k, α k * v k ≤ α i * v i := by simpa using hmem
    unfold highestOther
    split_ifs with hne
    · exact (Finset.sup'_le _ _ (fun j _ => hk j)).trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
    · exact mul_nonneg hα (le_max_right _ _)
  · rw [zero_mul]; exact mul_nonneg hα (le_max_right _ _)

lemma pw_T {n : ℕ} (tie : TieRule n) (P : Finset (Fin n)) (v : Fin n → ℝ) (i : Fin n) :
    allocT tie P v i * highestOtherT P v i ≤ (if i ∈ P then max (v i) 0 else 0) := by
  unfold allocT
  split_ifs with hw hiP
  · rw [one_mul]
    obtain ⟨hiP', hpick⟩ := hw
    have hne : (P.filter fun j => ∀ k ∈ P, v k ≤ v j).Nonempty := by
      obtain ⟨j, hjP, hj⟩ := Finset.exists_max_image P v ⟨i, hiP'⟩
      exact ⟨j, by simpa [hjP] using hj⟩
    have hmem := tie.pick_mem _ hne
    rw [hpick] at hmem
    have hk : ∀ k ∈ P, v k ≤ v i := (Finset.mem_filter.1 hmem).2
    unfold highestOtherT
    split_ifs with hne2
    · exact (Finset.sup'_le _ _ (fun j hj => hk j (Finset.mem_of_mem_erase hj))).trans
        (le_max_left _ _)
    · exact le_max_right _ _
  · exact absurd hw.1 hiP
  · rw [zero_mul]; exact le_max_right _ _
  · rw [zero_mul]

lemma sum_partWeight_mem {n : ℕ} (α : Fin n → ℝ) (i : Fin n) :
    ∑ P : Finset (Fin n), partWeight α P * (if i ∈ P then 1 else 0) = α i := by
  have h := Finset.prod_add (fun j => α j) (fun j => if j = i then 0 else 1 - α j)
    (Finset.univ : Finset (Fin n))
  have hl : ∏ j : Fin n, (α j + (if j = i then 0 else 1 - α j)) = α i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rw [Finset.prod_eq_one (fun j hj => by
      rw [if_neg (Finset.ne_of_mem_erase hj)]; ring)]
    simp
  rw [hl, Finset.powerset_univ] at h
  rw [h]
  refine Finset.sum_congr rfl (fun P _ => ?_)
  unfold partWeight
  rw [← Finset.compl_eq_univ_sdiff]
  split_ifs with hi
  · rw [mul_one]
    congr 1
    refine Finset.prod_congr rfl (fun j hj => ?_)
    rw [if_neg]; rintro rfl; exact (Finset.mem_compl.1 hj) hi
  · rw [mul_zero]
    rw [Finset.prod_eq_zero (Finset.mem_compl.2 hi) (by simp), mul_zero]

lemma partWeight_nonneg {n : ℕ} (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (P : Finset (Fin n)) : 0 ≤ partWeight α P := by
  unfold partWeight
  exact mul_nonneg (Finset.prod_nonneg fun j _ => (hα j).1)
    (Finset.prod_nonneg fun j _ => by linarith [(hα j).2])

lemma sT_le {n : ℕ} (μ : Measure (Fin n → ℝ))
    (hint : ∀ i, Integrable (fun v : Fin n → ℝ => v i) μ) (tie : TieRule n)
    (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    spendT μ tie α i ≤ α i * ∫ v, max (v i) 0 ∂μ := by
  unfold spendT
  rw [← sum_partWeight_mem α i, Finset.sum_mul]
  refine Finset.sum_le_sum (fun P _ => ?_)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (partWeight_nonneg α hα P)
  by_cases hi : i ∈ P
  · rw [if_pos hi, one_mul]
    refine integral_le_of_pw (posInt (hint i)) (fun v => le_max_right _ _) (fun v => ?_)
    simpa [hi] using pw_T tie P v i
  · rw [if_neg hi, zero_mul]
    have : ∀ v, allocT tie P v i * highestOtherT P v i = 0 := by
      intro v; unfold allocT; rw [if_neg (fun h => hi h.1), zero_mul]
    simp [this]

lemma sP_le {n : ℕ} (μ : Measure (Fin n → ℝ))
    (hint : ∀ i, Integrable (fun v : Fin n → ℝ => v i) μ) (tie : TieRule n)
    (α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (i : Fin n) :
    ∫ v, alloc tie α v i * highestOther α v i ∂μ ≤ α i * ∫ v, max (v i) 0 ∂μ := by
  rw [← integral_const_mul]
  exact integral_le_of_pw ((posInt (hint i)).const_mul _)
    (fun v => mul_nonneg (hα i).1 (le_max_right _ _)) (fun v => pw_P tie α (hα i).1 v)

/-- generic bookkeeping -/
lemma generic {n : ℕ} (ρ M : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i) (hM : ∀ i, 0 < M i)
    (C0 : ℝ) (hC0 : C0 = ⨅ i, min 1 (ρ i / M i)) (hn : Nonempty (Fin n))
    (s α : Fin n → ℝ) (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (hs : ∀ i, s i ≤ α i * M i)
    (heq : ∀ i, s i ≤ ρ i ∧ (1 - α i) * (ρ i - s i) = 0) :
    (∀ i, min 1 (ρ i / M i) ≤ α i) ∧ (∀ i, α i ∈ Set.Icc C0 1) ∧
      ∀ C : ℝ, 0 < C → C ≤ C0 → ∀ i, α i ∈ Set.Icc C 1 := by
  have hc : ∀ i, min 1 (ρ i / M i) ≤ α i := by
    intro i
    rcases eq_or_lt_of_le (hα i).2 with h1 | h1
    · rw [h1]; exact min_le_left _ _
    · have h2 : s i = ρ i := by
        have := (heq i).2
        rcases mul_eq_zero.1 this with h | h
        · linarith
        · linarith
      refine (min_le_right _ _).trans ?_
      rw [div_le_iff₀ (hM i)]
      linarith [hs i]
  have hbdd : BddBelow (Set.range fun i => min 1 (ρ i / M i)) := (Set.finite_range _).bddBelow
  have hC0le : ∀ i, C0 ≤ α i := fun i => hC0 ▸ (ciInf_le hbdd i).trans (hc i)
  refine ⟨hc, fun i => ⟨hC0le i, (hα i).2⟩, fun C _ hC i => ⟨hC.trans (hC0le i), (hα i).2⟩⟩

end AutobidSPPE.B4

open AutobidSPPE AutobidSPPE.Supplement

theorem solution {n : ℕ} (hn : 1 ≤ n) (μ : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ]
    (hint : ∀ i, Integrable (fun v : Fin n → ℝ => v i) μ) (ρ : Fin n → ℝ) (hρ : ∀ i, 0 < ρ i)
    (hM : ∀ i, 0 < ∫ v, max (v i) 0 ∂μ) (tie : TieRule n) :
    let M : Fin n → ℝ := fun i => ∫ v, max (v i) 0 ∂μ
    let c : Fin n → ℝ := fun i => min 1 (ρ i / M i)
    let C0 : ℝ := ⨅ i, c i
    let sP : (Fin n → ℝ) → Fin n → ℝ := fun α i => ∫ v, alloc tie α v i * highestOther α v i ∂μ
    let sT : (Fin n → ℝ) → Fin n → ℝ := fun α i => spendT μ tie α i
    0 < C0 ∧ C0 = min 1 (⨅ i, ρ i / M i) ∧
    (∀ α : Fin n → ℝ, (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, sP α i ≤ ρ i ∧ (1 - α i) * (ρ i - sP α i) = 0) →
      (∀ i, c i ≤ α i) ∧ (∀ i, α i ∈ Set.Icc C0 1) ∧
      ∀ C : ℝ, 0 < C → C ≤ C0 → ∀ i, α i ∈ Set.Icc C 1) ∧
    (∀ α : Fin n → ℝ, (∀ i, α i ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i, sT α i ≤ ρ i ∧ (1 - α i) * (ρ i - sT α i) = 0) →
      (∀ i, c i ≤ α i) ∧ (∀ i, α i ∈ Set.Icc C0 1) ∧
      ∀ C : ℝ, 0 < C → C ≤ C0 → ∀ i, α i ∈ Set.Icc C 1) := by
  intro M c C0 sP sT
  have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hbdd : BddBelow (Set.range c) := (Set.finite_range _).bddBelow
  have hbdd2 : BddBelow (Set.range fun i => ρ i / M i) := (Set.finite_range _).bddBelow
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := c)
    show 0 < ⨅ i, c i
    rw [← hi]
    exact lt_min one_pos (div_pos (hρ i) (hM i))
  · apply le_antisymm
    · refine le_min ((ciInf_le hbdd ⟨0, hn⟩).trans (min_le_left _ _)) ?_
      exact le_ciInf fun i => (ciInf_le hbdd i).trans (min_le_right _ _)
    · exact le_ciInf fun i => min_le_min le_rfl (ciInf_le hbdd2 i)
  · intro α hα heq
    exact AutobidSPPE.B4.generic ρ M hρ hM C0 rfl hne (sP α) α hα
      (fun i => AutobidSPPE.B4.sP_le μ hint tie α hα i) heq
  · intro α hα heq
    exact AutobidSPPE.B4.generic ρ M hρ hM C0 rfl hne (sT α) α hα
      (fun i => AutobidSPPE.B4.sT_le μ hint tie α hα i) heq
