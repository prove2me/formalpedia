-- Prove2me | solution 1 for FoundationsML.MultiClass.top_k_hinge_loss_lipschitz
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:58:35.998129+00:00
-- url     : https://prove2.me/submissions/f275ee9d-4ac6-4c87-84ad-6f3c4f17217d

import Mathlib

open Finset

namespace LDZ6Aux

lemma sup'_sub_le {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → ℝ) :
    |s.sup' hs f - s.sup' hs g| ≤ s.sup' hs (fun j => |f j - g j|) := by
  rw [abs_le]
  constructor
  · have : s.sup' hs g ≤ s.sup' hs f + s.sup' hs (fun j => |f j - g j|) := by
      refine Finset.sup'_le _ _ fun j hj => ?_
      have h1 := Finset.le_sup' f hj
      have h2 := Finset.le_sup' (fun j => |f j - g j|) hj
      linarith [abs_sub_comm (f j) (g j), le_abs_self (g j - f j)]
    linarith
  · have : s.sup' hs f ≤ s.sup' hs g + s.sup' hs (fun j => |f j - g j|) := by
      refine Finset.sup'_le _ _ fun j hj => ?_
      have h1 := Finset.le_sup' g hj
      have h2 := Finset.le_sup' (fun j => |f j - g j|) hj
      linarith [le_abs_self (f j - g j)]
    linarith

lemma sum_abs_le_card {c : ℕ} (A : Finset (Fin c)) (d : Fin c → ℝ) :
    ∑ j ∈ A, |d j| ≤ Real.sqrt A.card * Real.sqrt (∑ j, d j ^ 2) := by
  have hcs : (∑ j ∈ A, |d j|) ^ 2 ≤ (A.card : ℝ) * ∑ j ∈ A, |d j| ^ 2 := sq_sum_le_card_mul_sum_sq
  have hsq : ∑ j ∈ A, |d j| ^ 2 ≤ ∑ j, d j ^ 2 := by
    simp_rw [sq_abs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ A) fun j _ _ => sq_nonneg _
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  apply Real.le_sqrt_of_sq_le
  exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _))

end LDZ6Aux

open LDZ6Aux

theorem solution (c k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c) (y : Fin c) :
    let hS : (univ.powersetCard k : Finset (Finset (Fin c))).Nonempty :=
      powersetCard_nonempty.2 (by simpa using hkc)
    let Ψ : (Fin c → ℝ) → ℝ := fun t => max 0 ((1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y)))
    (∀ t t' : Fin c → ℝ, |Ψ t - Ψ t'| ≤
        (1 / Real.sqrt k) * Real.sqrt (∑ j, (t j - t' j) ^ 2) + |t y - t' y|) ∧
    (∀ t t' : Fin c → ℝ, ∀ M : ℝ, (∀ j, |t j - t' j| ≤ M) → |Ψ t - Ψ t'| ≤ 2 * M) := by
  intro hS Ψ
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hkR
  -- reduction to the inner maxima
  have red : ∀ t t' : Fin c → ℝ, |Ψ t - Ψ t'| ≤ (1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => |∑ j ∈ A, (t j - t' j)| + k * |t y - t' y|) := by
    intro t t'
    simp only [Ψ]
    rw [max_comm (0:ℝ), max_comm (0:ℝ)]
    refine ((abs_max_sub_max_le_abs _ _ (0:ℝ)).trans ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / k)]
    refine mul_le_mul_of_nonneg_left ((sup'_sub_le _ hS _ _).trans ?_) (by positivity)
    refine Finset.sup'_mono_fun fun A hA => ?_
    have hcard : A.card = k := (mem_powersetCard.1 hA).2
    rw [← sum_sub_distrib]
    have e : ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y - ((if y = j then 0 else 1) + t' j - t' y)) =
        ∑ j ∈ A, (t j - t' j) - k * (t y - t' y) := by
      rw [← hcard]
      simp only [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e]
    refine (abs_sub _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hkR]
  refine ⟨fun t t' => (red t t').trans ?_, fun t t' M hM => (red t t').trans ?_⟩
  · have : ∀ A ∈ (univ.powersetCard k : Finset (Finset (Fin c))),
        |∑ j ∈ A, (t j - t' j)| + k * |t y - t' y| ≤
          Real.sqrt k * Real.sqrt (∑ j, (t j - t' j) ^ 2) + k * |t y - t' y| := by
      intro A hA
      have hcard : A.card = k := (mem_powersetCard.1 hA).2
      have := sum_abs_le_card A (fun j => t j - t' j)
      rw [hcard] at this
      linarith [abs_sum_le_sum_abs (fun j => t j - t' j) A]
    calc (1 / (k : ℝ)) * (univ.powersetCard k).sup' hS
          (fun A => |∑ j ∈ A, (t j - t' j)| + k * |t y - t' y|)
        ≤ (1 / (k : ℝ)) * (Real.sqrt k * Real.sqrt (∑ j, (t j - t' j) ^ 2) + k * |t y - t' y|) :=
          mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ this) (by positivity)
      _ = (1 / (k : ℝ) * Real.sqrt k) * Real.sqrt (∑ j, (t j - t' j) ^ 2) +
            (1 / (k : ℝ) * k) * |t y - t' y| := by ring
      _ = _ := by
          have hk2 : 1 / (k : ℝ) * Real.sqrt k = 1 / Real.sqrt k := by
            rw [eq_div_iff hsk.ne', mul_assoc, Real.mul_self_sqrt hkR.le]
            field_simp
          have hk3 : 1 / (k : ℝ) * k = 1 := by field_simp
          rw [hk2, hk3, one_mul]
  · have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y)
    have : ∀ A ∈ (univ.powersetCard k : Finset (Finset (Fin c))),
        |∑ j ∈ A, (t j - t' j)| + k * |t y - t' y| ≤ k * M + k * M := by
      intro A hA
      have hcard : A.card = k := (mem_powersetCard.1 hA).2
      have h1 : |∑ j ∈ A, (t j - t' j)| ≤ k * M := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ A, |t j - t' j| ≤ ∑ _j ∈ A, M := sum_le_sum fun j _ => hM j
          _ = k * M := by rw [sum_const, hcard, nsmul_eq_mul]
      have h2 : (k : ℝ) * |t y - t' y| ≤ k * M := mul_le_mul_of_nonneg_left (hM y) hkR.le
      linarith
    calc (1 / (k : ℝ)) * (univ.powersetCard k).sup' hS
          (fun A => |∑ j ∈ A, (t j - t' j)| + k * |t y - t' y|)
        ≤ (1 / (k : ℝ)) * (k * M + k * M) :=
          mul_le_mul_of_nonneg_left (Finset.sup'_le _ _ this) (by positivity)
      _ = 2 * M := by field_simp; ring
