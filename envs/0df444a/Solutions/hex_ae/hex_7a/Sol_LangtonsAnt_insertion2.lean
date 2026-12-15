-- Prove2me | solution 1 for LangtonsAnt.insertion2
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:17.065439+00:00
-- url     : https://prove2.me/submissions/8433358d-abad-470f-af40-910c28a5b6e0

import Definitions.hex_fe.hex_0b.Def_LangtonsAnt_Stretch
import Theorems.hex_42.hex_31.Thm_LangtonsAnt_crossing_backward
import Theorems.hex_88.hex_3a.Thm_LangtonsAnt_crossing_forward
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add
import Theorems.hex_11.hex_f5.Thm_LangtonsAnt_run_stretchN_safe
import Theorems.hex_70.hex_d3.Thm_LangtonsAnt_stretchN_seam

open LangtonsAnt in
theorem solution {L₁ L₂ : Leveling} {P : Nat} (hP : 0 < P) (n₁ : Nat) {n₂ : Nat} {σ : State}
    {s₁ s₂ : Int} {τ : State} {a b : Int} {m₁ m₂ : Nat}
    (h : Guarded2 L₁ L₂ P n₂ σ s₁ s₂ τ a b m₁ m₂) :
    ∃ k, run k σ = τ ∧
      run (k + P * n₁ * m₁ + P * n₂ * m₂) (stretchN L₁ s₁ n₁ (stretchN L₂ s₂ n₂ σ))
        = stretchN L₁ a n₁ (stretchN L₂ b n₂ τ) := by
  induction h with
  | start => exact ⟨0, rfl, rfl⟩
  | @step τ a b m₁ m₂ _ h2 h1 ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k + 1, ?_, ?_⟩
    · rw [run_add, e1]; rfl
    · have e : k + 1 + P * n₁ * m₁ + P * n₂ * m₂ = (k + P * n₁ * m₁ + P * n₂ * m₂) + 1 := by omega
      rw [e, run_add, e2, run_stretchN_safe h1 n₁, run_stretchN_safe h2 n₂]
      rfl
  | @seamInner τ a b b' m₁ m₂ _ hb ih =>
    obtain ⟨k, e1, e2⟩ := ih
    exact ⟨k, e1, by rw [e2, hb]⟩
  | @seamOuterUp τ a a' b m₁ m₂ _ ha hper hant ih =>
    obtain ⟨k, e1, e2⟩ := ih
    exact ⟨k, e1, by rw [e2, stretchN_seam L₁ a a' ha n₁ _ hper hant]⟩
  | @seamOuterDown τ a a' b m₁ m₂ _ ha hper hant ih =>
    obtain ⟨k, e1, e2⟩ := ih
    exact ⟨k, e1, by rw [e2, ← stretchN_seam L₁ a' a ha n₁ _ hper hant]⟩
  | @innerForward τ a b b' m₁ m₂ _ hc hs ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + P * n₁ * m₁ + P * n₂ * (m₂ + 1) = (k + P * n₁ * m₁ + P * n₂ * m₂) + P * n₂ := by
      rw [Nat.mul_succ]; omega
    rw [e, run_add, e2, run_stretchN_safe hs n₁, crossing_forward hP n₂ τ b' b hc]
  | @innerBackward τ a b b' m₁ m₂ _ hc hs ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + P * n₁ * m₁ + P * n₂ * (m₂ + 1) = (k + P * n₁ * m₁ + P * n₂ * m₂) + P * n₂ := by
      rw [Nat.mul_succ]; omega
    rw [e, run_add, e2, run_stretchN_safe hs n₁, crossing_backward hP n₂ τ b b' hc]
  | @outerForward τ a a' b m₁ m₂ _ hc ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + P * n₁ * (m₁ + 1) + P * n₂ * m₂ = (k + P * n₁ * m₁ + P * n₂ * m₂) + P * n₁ := by
      rw [Nat.mul_succ]; omega
    rw [e, run_add, e2]
    exact crossing_forward hP n₁ _ a' a hc
  | @outerBackward τ a a' b m₁ m₂ _ hc ih =>
    obtain ⟨k, e1, e2⟩ := ih
    refine ⟨k, e1, ?_⟩
    have e : k + P * n₁ * (m₁ + 1) + P * n₂ * m₂ = (k + P * n₁ * m₁ + P * n₂ * m₂) + P * n₁ := by
      rw [Nat.mul_succ]; omega
    rw [e, run_add, e2]
    exact crossing_backward hP n₁ _ a a' hc
