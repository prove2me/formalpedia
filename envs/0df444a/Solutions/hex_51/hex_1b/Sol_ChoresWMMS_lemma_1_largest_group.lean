-- Prove2me | solution 1 for ChoresWMMS.lemma_1_largest_group
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:44:50.020927+00:00
-- url     : https://prove2.me/submissions/0d9c651d-1707-49a3-b399-c859bff20e6b

import Theorems.hex_df.hex_54.Thm_ChoresWMMS_claim_7_gamma_disjoint

namespace ChoresWMMS
namespace LPx

open Finset

variable {n m : ℕ}

theorem groupTotal_nonneg [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (j : ℕ) :
    0 ≤ groupTotal I j := by
  unfold groupTotal groupWeight
  split_ifs with h
  · apply mul_nonneg (Nat.cast_nonneg _)
    have hx := (weightValues I).orderEmbOfFin_mem rfl
      ⟨numGroups I - j, by have := h.1; have := h.2; simp only [numGroups] at *; omega⟩
    simp only [weightValues, mem_image] at hx
    obtain ⟨b, -, hb⟩ := hx
    exact le_of_lt (lt_of_lt_of_eq (hI.1.1 b) hb)
  · simp

theorem groupWeight_nonneg (I : Instance (Fin n) (Fin m)) (hv : I.Valid) (q : ℕ) :
    0 ≤ groupWeight I q := by
  unfold groupWeight
  split_ifs with h
  · have hmem := Finset.orderEmbOfFin_mem (weightValues I) rfl
      ⟨numGroups I - q, by have := h.1; have := h.2; simp only [numGroups] at *; omega⟩
    unfold weightValues at hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
    unfold weightValues
    rw [← ha]; exact (hv.1 a).le
  · exact le_refl 0

theorem threshold_nonneg [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I) (r : ℕ) :
    0 ≤ threshold I r :=
  div_nonneg (sum_nonneg fun j _ => groupTotal_nonneg I hI j) (groupWeight_nonneg I hI.1 r)

theorem threshold_mono [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (a : ℕ) (ha : 1 ≤ a) : ∀ b, a ≤ b → b ≤ numGroups I → threshold I a ≤ threshold I b := by
  intro b
  induction b with
  | zero => intro h; omega
  | succ b ih =>
    intro hab hbk
    rcases Nat.eq_or_lt_of_le hab with h | h
    · rw [h]
    · have h1 := ih (by omega) (by omega)
      have h2 := (claim_7_gamma_disjoint I hI b (by omega) hbk).2.1
      have h3 := threshold_nonneg I hI b
      have h4 : (0 : ℝ) ≤ groupSize I b := Nat.cast_nonneg _
      linarith

end LPx
end ChoresWMMS

open ChoresWMMS ChoresWMMS.LPx Finset in
theorem solution {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m)) (hI : IsCanonical I)
    (hk : 1 ≤ numGroups I) (h : ℕ) (hh : 1 ≤ h) :
    threshold I 1 = 0 ∧
    (∀ a b, 1 ≤ a → a ≤ b → b ≤ numGroups I → threshold I a ≤ threshold I b) ∧
    ∃ p, 1 ≤ p ∧ p ≤ numGroups I ∧ threshold I p ≤ ((h - 1 : ℕ) : ℝ) ∧
      (p < numGroups I → ((h - 1 : ℕ) : ℝ) < threshold I (p + 1)) ∧
      ∀ q, 1 ≤ q → q ≤ p → threshold I q ≤ ((h - 1 : ℕ) : ℝ) := by
  have hL1 : threshold I 1 = 0 := by simp [threshold]
  have hmono := fun a b ha hab hbk => threshold_mono I hI a ha b hab hbk
  refine ⟨hL1, hmono, ?_⟩
  set F := (Icc 1 (numGroups I)).filter (fun p => threshold I p ≤ ((h - 1 : ℕ) : ℝ)) with hF
  have h1F : 1 ∈ F := by
    simp only [hF, mem_filter, mem_Icc]; refine ⟨⟨le_refl 1, hk⟩, ?_⟩; rw [hL1]; positivity
  have hne : F.Nonempty := ⟨1, h1F⟩
  set p := F.max' hne with hp
  have hpF : p ∈ F := max'_mem F hne
  simp only [hF, mem_filter, mem_Icc] at hpF
  refine ⟨p, hpF.1.1, hpF.1.2, hpF.2, ?_, ?_⟩
  · intro hpk
    by_contra hc
    push Not at hc
    have : p + 1 ∈ F := by
      simp only [hF, mem_filter, mem_Icc]; exact ⟨⟨by omega, by omega⟩, hc⟩
    have := le_max' F (p + 1) this
    omega
  · intro q hq hqp
    exact le_trans (hmono q p hq hqp hpF.1.2) hpF.2
