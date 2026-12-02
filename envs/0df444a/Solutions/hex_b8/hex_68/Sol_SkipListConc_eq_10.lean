-- Prove2me | solution 1 for SkipListConc.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T04:58:17.000816+00:00
-- url     : https://prove2.me/submissions/cd7f53b8-8b8a-46be-af63-05b4396db864

import Mathlib
import Definitions.hex_7b.hex_08.Def_SkipListConc_height
import Definitions.hex_5d.hex_8a.Def_SkipListConc_totalCost
import Definitions.hex_d4.hex_ce.Def_SkipListConc_Wlev
import Definitions.hex_29.hex_d0.Def_SkipListConc_Chor

section
namespace SkipListConc.Dev.E10

lemma height_pos (p : ℝ) {K : ℕ} {α Ω : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (ω : Ω) :
    ∀ j, 1 ≤ SkipListConc.height p ξ x j ω
  | 0 => by simp [SkipListConc.height]
  | 1 => by simp [SkipListConc.height]; omega
  | j + 2 => by
      have := height_pos p ξ x ω (j + 1)
      unfold SkipListConc.height
      split_ifs <;> omega

lemma height_mono (p : ℝ) {K : ℕ} {α Ω : Type*}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (ω : Ω) :
    Monotone (fun j => SkipListConc.height p ξ x j ω) := by
  apply monotone_nat_of_le_succ
  intro j
  cases j with
  | zero =>
      have h0 : SkipListConc.height p ξ x 0 ω = 1 := by simp [SkipListConc.height]
      show SkipListConc.height p ξ x 0 ω ≤ SkipListConc.height p ξ x 1 ω
      rw [h0]; exact height_pos p ξ x ω 1
  | succ j =>
      show SkipListConc.height p ξ x (j + 1) ω ≤ SkipListConc.height p ξ x (j + 2) ω
      conv_rhs => unfold SkipListConc.height
      split_ifs <;> omega

lemma step_bound {α : Type*} [LinearOrder α] (S : Finset α) (h : α → ℕ) (x : α) (hx : x ∈ S)
    (L : ℕ) (hS : ∀ y ∈ S, h y ≤ L) (h1 : 1 ≤ h x) :
    SkipListConc.searchCost S h x ≤
      ∑ ℓ ∈ Finset.Icc (h x) L, (1 + SkipListConc.levelSteps S h x ℓ) := by
  unfold SkipListConc.searchCost
  apply Finset.sum_le_sum_of_subset
  apply Finset.Icc_subset_Icc le_rfl
  exact Finset.sup_le hS

end SkipListConc.Dev.E10

namespace SkipListConc

theorem chk_eq_10 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {K : ℕ} {α Ω : Type*} [LinearOrder α]
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (σ : List α) (L : ℕ) (hL : 1 ≤ L) :
    ∀ ω : Ω, (∀ x ∈ σ.toFinset, height p ξ x (σ.count x) ω ≤ L) →
      totalCost p ξ σ ω ≤ Wlev p ξ σ L ω + Chor p ξ σ L ω := by
  intro ω hE
  have hsrv : ∀ t : Fin σ.length, 1 ≤ servedHeight p ξ σ t ω := fun t =>
    Dev.E10.height_pos p ξ (σ.get t) ω _
  have hbound : ∀ t : Fin σ.length,
      searchCost (presentAt σ t) (fun y => heightAt p ξ σ t y ω) (σ.get t) ≤
        ∑ ℓ ∈ Finset.Icc 1 L,
          if servedHeight p ξ σ t ω ≤ ℓ then 1 + gapA p ξ σ ℓ t ω else 0 := by
    intro t
    have hx : σ.get t ∈ presentAt σ t := by
      unfold presentAt
      rw [List.mem_toFinset]
      have : t.1 < (σ.take (t.1 + 1)).length := by simp
      have := List.getElem_mem this
      simpa [List.getElem_take] using this
    refine (Dev.E10.step_bound _ _ _ hx L ?_ (hsrv t)).trans ?_
    · intro y hy
      have hy' : y ∈ σ.toFinset := by
        unfold presentAt at hy
        exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hy))
      refine le_trans ?_ (hE y hy')
      exact Dev.E10.height_mono p ξ y ω
        (((List.take_sublist _ _).count_le y))
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      apply Finset.sum_le_sum_of_subset
      intro ℓ hℓ
      have : 1 ≤ heightAt p ξ σ t (σ.get t) ω := hsrv t
      simp only [Finset.mem_Icc, Finset.mem_filter] at hℓ ⊢
      refine ⟨⟨by omega, hℓ.2⟩, hℓ.1⟩
  calc totalCost p ξ σ ω
      ≤ ∑ t : Fin σ.length, ∑ ℓ ∈ Finset.Icc 1 L,
          (if servedHeight p ξ σ t ω ≤ ℓ then 1 + gapA p ξ σ ℓ t ω else 0) :=
        Finset.sum_le_sum fun t _ => hbound t
    _ = ∑ ℓ ∈ Finset.Icc 1 L, ∑ t : Fin σ.length,
          (if servedHeight p ξ σ t ω ≤ ℓ then 1 + gapA p ξ σ ℓ t ω else 0) := Finset.sum_comm
    _ = Wlev p ξ σ L ω + Chor p ξ σ L ω := by
        unfold Wlev Chor levelW levelC
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ℓ _
        rw [← Finset.sum_filter, Finset.sum_add_distrib]
        simp

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_eq_10 := @SkipListConc.chk_eq_10
