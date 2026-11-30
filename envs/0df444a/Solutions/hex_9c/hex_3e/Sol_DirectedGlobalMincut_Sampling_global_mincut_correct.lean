-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.global_mincut_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:47:08.522396+00:00
-- url     : https://prove2.me/submissions/4a613190-7073-4e7d-a182-b85d2ec82bdd

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
import Theorems.hex_d1.hex_b7.Thm_DirectedGlobalMincut_Sampling_sampling_recovery_correct
import Theorems.hex_c3.hex_b1.Thm_DirectedGlobalMincut_Sampling_global_via_rooted

open Classical
open DirectedGlobalMincut.Sampling BasicPackArb.Main

namespace GC

lemma pmf_sum_one {α : Type} [Fintype α] (μ : PMF α) : ∑ a, (μ a).toReal = 1 := by
  have h := μ.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), h, ENNReal.toReal_one]

lemma prod_sum_one {α : Type} [Fintype α] (μ : PMF α) (R : ℕ) :
    ∑ x : Fin R → α, ∏ i, (μ (x i)).toReal = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin R) (a : α) => (μ a).toReal)]
  simp [pmf_sum_one]

end GC

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ)
    (k₁ k₂ : ℕ) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    (hcut₁ : ∀ S, IsRootedCut r S → k₁ ≤ ∑ e ∈ G.enteringArcs S, w e)
    (hcut₂ : ∀ S, IsRootedCut r S → k₂ ≤ ∑ e ∈ (reverseGraph G).enteringArcs S, w e)
    (U₁ U₂ : Finset (Fin n)) (hU₁ : IsRootedCut r U₁) (hU₂ : IsRootedCut r U₂)
    (hU₁k : ∑ e ∈ G.enteringArcs U₁, w e = k₁) (hU₂k : ∑ e ∈ (reverseGraph G).enteringArcs U₂, w e = k₂)
    (L₁ L₂ : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₁k : L₁ ≤ k₁) (hL₂k : L₂ ≤ k₂)
    (hk₁L : (k₁ : ℝ) < 4 / 3 * L₁) (hk₂L : (k₂ : ℝ) < 4 / 3 * L₂)
    (t : ℕ) (ht : 16 * n ≤ 2 ^ t) (R : ℕ) (rec₁ rec₂ : Finset (Fin m) → Finset (Fin n))
    (hrec₁ : ∀ T, IsTree G r T → IsRootedCut r (rec₁ T))
    (hrec₁' : ∀ T, IsTree G r T →
      (∃ V, IsRootedMinimum G (fun e => (w e : ℝ)) r V ∧ OneRespects G T V) →
      IsRootedMinimum G (fun e => (w e : ℝ)) r (rec₁ T))
    (hrec₂ : ∀ T, IsTree (reverseGraph G) r T → IsRootedCut r (rec₂ T))
    (hrec₂' : ∀ T, IsTree (reverseGraph G) r T →
      (∃ V, IsRootedMinimum (reverseGraph G) (fun e => (w e : ℝ)) r V ∧
        OneRespects (reverseGraph G) T V) →
      IsRootedMinimum (reverseGraph G) (fun e => (w e : ℝ)) r (rec₂ T)) :
    ∃ μ₁ μ₂ : PMF (Finset (Fin m)), (∀ T ∈ μ₁.support, IsTree G r T) ∧
      (∀ T ∈ μ₂.support, IsTree (reverseGraph G) r T) ∧
      ∑ x : Fin R → Finset (Fin m), ∑ y : Fin R → Finset (Fin m),
        (∏ i, (μ₁ (x i)).toReal) * (∏ i, (μ₂ (y i)).toReal) *
        (if ∀ i₀ j₀,
            (∀ i, cutWeight G (fun e => (w e : ℝ)) (rec₁ (x i₀)) ≤
              cutWeight G (fun e => (w e : ℝ)) (rec₁ (x i))) →
            (∀ j, cutWeight (reverseGraph G) (fun e => (w e : ℝ)) (rec₂ (y j₀)) ≤
              cutWeight (reverseGraph G) (fun e => (w e : ℝ)) (rec₂ (y j))) →
            IsMinimumCut G (fun e => (w e : ℝ))
              (if cutWeight G (fun e => (w e : ℝ)) (rec₁ (x i₀)) ≤
                  cutWeight (reverseGraph G) (fun e => (w e : ℝ)) (rec₂ (y j₀))
                then rec₁ (x i₀) else Finset.univ \ rec₂ (y j₀))
          then 0 else 1) ≤ 2 * (1 / 2) ^ R := by
  obtain ⟨μ₁, hs₁, hb₁⟩ := sampling_recovery_correct G r w k₁ hk₁ hcut₁ U₁ hU₁ hU₁k L₁ hL₁ hL₁k hk₁L
    t ht R rec₁ hrec₁ hrec₁'
  obtain ⟨μ₂, hs₂, hb₂⟩ := sampling_recovery_correct (reverseGraph G) r w k₂ hk₂ hcut₂ U₂ hU₂ hU₂k
    L₂ hL₂ hL₂k hk₂L t ht R rec₂ hrec₂ hrec₂'
  refine ⟨μ₁, μ₂, hs₁, hs₂, ?_⟩
  set w' : Fin m → ℝ := fun e => (w e : ℝ)
  set p₁ : (Fin R → Finset (Fin m)) → ℝ := fun x => ∏ i, (μ₁ (x i)).toReal
  set p₂ : (Fin R → Finset (Fin m)) → ℝ := fun y => ∏ i, (μ₂ (y i)).toReal
  set b₁ : (Fin R → Finset (Fin m)) → ℝ := fun x =>
    if ∀ i0, (∀ i, cutWeight G w' (rec₁ (x i0)) ≤ cutWeight G w' (rec₁ (x i))) →
      IsRootedMinimum G w' r (rec₁ (x i0)) then 0 else 1
  set b₂ : (Fin R → Finset (Fin m)) → ℝ := fun y =>
    if ∀ i0, (∀ i, cutWeight (reverseGraph G) w' (rec₂ (y i0)) ≤
        cutWeight (reverseGraph G) w' (rec₂ (y i))) →
      IsRootedMinimum (reverseGraph G) w' r (rec₂ (y i0)) then 0 else 1
  have hp₁ : ∀ x, 0 ≤ p₁ x := fun x => Finset.prod_nonneg (fun i _ => ENNReal.toReal_nonneg)
  have hp₂ : ∀ y, 0 ≤ p₂ y := fun y => Finset.prod_nonneg (fun i _ => ENNReal.toReal_nonneg)
  have hpt : ∀ x y, (if ∀ i₀ j₀,
            (∀ i, cutWeight G w' (rec₁ (x i₀)) ≤ cutWeight G w' (rec₁ (x i))) →
            (∀ j, cutWeight (reverseGraph G) w' (rec₂ (y j₀)) ≤
              cutWeight (reverseGraph G) w' (rec₂ (y j))) →
            IsMinimumCut G w'
              (if cutWeight G w' (rec₁ (x i₀)) ≤ cutWeight (reverseGraph G) w' (rec₂ (y j₀))
                then rec₁ (x i₀) else Finset.univ \ rec₂ (y j₀))
          then (0 : ℝ) else 1) ≤ b₁ x + b₂ y := by
    intro x y
    by_cases g₁ : ∀ i0, (∀ i, cutWeight G w' (rec₁ (x i0)) ≤ cutWeight G w' (rec₁ (x i))) →
      IsRootedMinimum G w' r (rec₁ (x i0))
    · by_cases g₂ : ∀ i0, (∀ i, cutWeight (reverseGraph G) w' (rec₂ (y i0)) ≤
          cutWeight (reverseGraph G) w' (rec₂ (y i))) →
        IsRootedMinimum (reverseGraph G) w' r (rec₂ (y i0))
      · rw [if_pos]
        · simp only [b₁, b₂]; split_ifs <;> norm_num
        · intro i₀ j₀ h1 h2
          exact global_via_rooted G w' r _ _ (g₁ i₀ h1) (g₂ j₀ h2)
      · have : b₂ y = 1 := by simp only [b₂]; rw [if_neg g₂]
        have h0 : 0 ≤ b₁ x := by simp only [b₁]; split_ifs <;> norm_num
        rw [this]; split_ifs <;> linarith
    · have : b₁ x = 1 := by simp only [b₁]; rw [if_neg g₁]
      have h0 : 0 ≤ b₂ y := by simp only [b₂]; split_ifs <;> norm_num
      rw [this]; split_ifs <;> linarith
  calc _ ≤ ∑ x : Fin R → Finset (Fin m), ∑ y : Fin R → Finset (Fin m),
          p₁ x * p₂ y * (b₁ x + b₂ y) := by
        apply Finset.sum_le_sum; intro x _
        apply Finset.sum_le_sum; intro y _
        exact mul_le_mul_of_nonneg_left (hpt x y) (mul_nonneg (hp₁ x) (hp₂ y))
    _ = (∑ x, p₁ x * b₁ x) * (∑ y, p₂ y) + (∑ x, p₁ x) * (∑ y, p₂ y * b₂ y) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro y _
        ring
    _ ≤ (1 / 2) ^ R * 1 + 1 * (1 / 2) ^ R := by
        rw [show (∑ y, p₂ y) = 1 from GC.prod_sum_one μ₂ R,
          show (∑ x, p₁ x) = 1 from GC.prod_sum_one μ₁ R]
        have e1 : ∑ x, p₁ x * b₁ x ≤ (1 / 2) ^ R := hb₁
        have e2 : ∑ y, p₂ y * b₂ y ≤ (1 / 2) ^ R := hb₂
        linarith
    _ = 2 * (1 / 2) ^ R := by ring
