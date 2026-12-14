-- Prove2me | solution 1 for ProjSchedTW.ActiveSchedules.schedule_classes_nested
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T23:35:27.797249+00:00
-- url     : https://prove2.me/submissions/30548f4a-50fb-4634-b093-16278d78af95

import Mathlib
import Definitions.hex_3d.hex_a9.Def_ProjSchedTW_ActiveSchedules_Project
import Definitions.hex_11.hex_98.Def_ProjSchedTW_ActiveSchedules_Shifts
set_option autoImplicit false
namespace ProjSchedTW.ActiveSchedules

lemma convex_feasible {n : ℕ} {K : Type} (P : Project n K) (S S' : Fin (n + 2) → ℝ)
    (hS : S ∈ feasibleSet P) (hS' : S' ∈ feasibleSet P)
    (hO : scheduleOrder P S ⊆ scheduleOrder P S') (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : a • S + b • S' ∈ feasibleSet P := by
  obtain ⟨⟨hT0, hTn, hTa⟩, hR0, hRn, hRu⟩ := hS
  obtain ⟨⟨hT0', hTn', hTa'⟩, hR0', hRn', hRu'⟩ := hS'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp [hT0, hT0']
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hTn i, hTn' i]
  · intro e he
    have h1 := hTa e he
    have h2 := hTa' e he
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd : (P.δ e.1 e.2 : ℝ) = a * P.δ e.1 e.2 + b * P.δ e.1 e.2 := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
  · simp [hT0, hT0']
  · intro i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hTn i, hTn' i]
  · intro k t ht
    set T := a • S + b • S' with hT
    classical
    by_cases hne : (activeSet P T t).Nonempty
    · obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image _ S hne
      have key : activeSet P T t ⊆ activeSet P S (S i0) := by
        intro j hj
        have hj' := hj
        have hi0' := hi0
        simp only [activeSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj' hi0' ⊢
        refine ⟨hmax j hj, ?_⟩
        by_contra hcon
        push_neg at hcon
        by_cases hji : j = i0
        · subst hji
          have : T j = a * S j + b * S' j := rfl
          have hp : (0:ℝ) ≤ P.p j := Nat.cast_nonneg _
          have := hj'.1; have := hj'.2
          linarith
        · have hmem : (j, i0) ∈ scheduleOrder P S := ⟨hji, hcon⟩
          have h2 := hO hmem
          have h2' : S' j + (P.p j : ℝ) ≤ S' i0 := h2.2
          have h3 : T i0 = a * S i0 + b * S' i0 := rfl
          have h4 : T j = a * S j + b * S' j := rfl
          have h5 := hi0'.1
          have h6 := hj'.2
          nlinarith
      have hsub : usage P T k t ≤ usage P S k (S i0) := by
        unfold usage
        exact Finset.sum_le_sum_of_subset key
      exact hsub.trans (hRu k _ (hRn i0))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have : usage P T k t = 0 := by simp [usage, hne]
      omega

lemma main {n : ℕ} {K : Type} (P : Project n K) (S : Fin (n + 2) → ℝ) :
    (IsActive P S → IsSemiactive P S) ∧
      (IsSemiactive P S → IsPseudoactive P S) ∧
      (IsPseudoactive P S → IsQuasiactive P S) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hS, hn⟩
    refine ⟨hS, ?_⟩
    rintro ⟨S', hl, hs⟩
    exact hn ⟨S', hl.1, hs⟩
  · rintro ⟨hS, hn⟩
    refine ⟨hS, ?_⟩
    rintro ⟨S', ⟨hg, hmono⟩, hs⟩
    apply hn
    refine ⟨S', ⟨hg, ?_⟩, hs⟩
    obtain ⟨_, hS', _⟩ := hg
    have hpath : ∀ τ : unitInterval, (S + (τ : ℝ) • (S' - S)) ∈ feasibleSet P := by
      intro τ
      have h0 := τ.2.1
      have h1 := τ.2.2
      rcases hmono with hO | hO
      · have := convex_feasible P S S' hS hS' hO (1 - τ) τ (by linarith) h0 (by ring)
        convert this using 1
        ext i; simp; ring
      · have := convex_feasible P S' S hS' hS hO τ (1 - τ) h0 (by linarith) (by ring)
        convert this using 1
        ext i; simp; ring
    refine ⟨fun τ => S + (τ : ℝ) • (S' - S), ?_, ?_, ?_, hpath⟩
    · fun_prop
    · ext i; simp
    · ext i; simp
  · rintro ⟨hS, hn⟩
    refine ⟨hS, ?_⟩
    rintro ⟨S', ⟨hg, hp⟩, hs⟩
    exact hn ⟨S', ⟨hg, Or.inl hp⟩, hs⟩

end ProjSchedTW.ActiveSchedules

open ProjSchedTW.ActiveSchedules in
theorem solution {n : ℕ} {K : Type} (P : ProjSchedTW.ActiveSchedules.Project n K)
    (S : Fin (n + 2) → ℝ) :
    (ProjSchedTW.ActiveSchedules.IsActive P S → ProjSchedTW.ActiveSchedules.IsSemiactive P S) ∧
      (ProjSchedTW.ActiveSchedules.IsSemiactive P S → ProjSchedTW.ActiveSchedules.IsPseudoactive P S) ∧
      (ProjSchedTW.ActiveSchedules.IsPseudoactive P S → ProjSchedTW.ActiveSchedules.IsQuasiactive P S) :=
  ProjSchedTW.ActiveSchedules.main P S
