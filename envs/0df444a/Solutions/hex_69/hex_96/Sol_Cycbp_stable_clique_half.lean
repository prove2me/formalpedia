-- Prove2me | solution 1 for Cycbp.stable_clique_half
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:47:03.919998+00:00
-- url     : https://prove2.me/submissions/7c8b8eab-4adb-49e6-9b8f-558a3f27ddd2

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_f2.hex_46.Thm_Cycbp_finset_enum
import Theorems.hex_f0.hex_b5.Thm_Cycbp_card_minus_two
import Mathlib.Data.List.GetD

open Cycbp
universe u

theorem solution {V : Type u} [Fintype V] {k : ℕ} (hk4 : 4 ≤ k) (heven : Even k)
    {S : SimpleGraph V} (hst : step k S = S) (s : V → Bool)
    (hcross : ∀ x y, x ≠ y → s x ≠ s y → S.Adj x y)
    (hsz : ∀ b : Bool, k ≤ 2 * (Finset.univ.filter (fun v => s v = b)).card)
    {b : Bool} {z z' : V} (hz : s z = b) (hz' : s z' = b) (hzz : S.Adj z z')
    {y y' : V} (hy : s y = !b) (hy' : s y' = !b) (hyy : y ≠ y') : S.Adj y y' := by
  have : DecidableEq V := Classical.decEq V
  obtain ⟨n, hn⟩ := heven
  have hnb : Bool.not b ≠ b := by cases b <;> decide
  -- the two enumerations
  have cA1 := card_minus_two s (!b) y y'
  have cA2 := hsz (!b)
  have cB1 := card_minus_two s b z z'
  have cB2 := hsz b
  set A0 := Finset.univ.filter (fun v => s v = !b ∧ v ≠ y ∧ v ≠ y') with hA0
  set B0 := Finset.univ.filter (fun v => s v = b ∧ v ≠ z ∧ v ≠ z') with hB0
  have cA : n - 2 ≤ A0.card := by omega
  have cB : n - 2 ≤ B0.card := by omega
  obtain ⟨α, hαm, hαi⟩ := finset_enum A0 y
  obtain ⟨β, hβm, hβi⟩ := finset_enum B0 y
  have hA : ∀ i, i < n - 2 → s (α i) = !b ∧ α i ≠ y ∧ α i ≠ y' := fun i hi => by
    have := hαm i (by omega)
    rw [hA0, Finset.mem_filter] at this
    exact this.2
  have hB : ∀ i, i < n - 2 → s (β i) = b ∧ β i ≠ z ∧ β i ≠ z' := fun i hi => by
    have := hβm i (by omega)
    rw [hB0, Finset.mem_filter] at this
    exact this.2
  have hAi : ∀ i j, i < n - 2 → j < n - 2 → α i = α j → i = j := fun i j hi hj e =>
    hαi i j (by omega) (by omega) e
  have hBi : ∀ i j, i < n - 2 → j < n - 2 → β i = β j → i = j := fun i j hi hj e =>
    hβi i j (by omega) (by omega) e
  -- the path
  let f : ℕ → V := fun t => if t = 0 then y else if t < k - 3 then
    (if t % 2 = 0 then α (t / 2 - 1) else β (t / 2))
    else if t = k - 3 then z else if t = k - 2 then z' else y'
  have fR0 : f 0 = y := by simp only [f, ite_true]
  have fR1 : ∀ t, 0 < t → t < k - 3 → t % 2 = 0 → f t = α (t / 2 - 1) := fun t h0 h1 h2 => by
    simp only [f, show t ≠ 0 by omega, h1, h2, ite_true, ite_false]
  have fR2 : ∀ t, t < k - 3 → t % 2 = 1 → f t = β (t / 2) := fun t h1 h2 => by
    simp only [f, show t ≠ 0 by omega, h1, h2, ite_true, ite_false, show (1 : ℕ) ≠ 0 by omega]
  have fR3 : f (k - 3) = z := by
    simp only [f, show k - 3 ≠ 0 by omega, lt_irrefl, ite_true, ite_false]
  have fR4 : f (k - 2) = z' := by
    simp only [f, show k - 2 ≠ 0 by omega, show ¬ (k - 2 < k - 3) by omega,
      show k - 2 ≠ k - 3 by omega, ite_true, ite_false]
  have fR5 : f (k - 1) = y' := by
    simp only [f, show k - 1 ≠ 0 by omega, show ¬ (k - 1 < k - 3) by omega,
      show k - 1 ≠ k - 3 by omega, show k - 1 ≠ k - 2 by omega, ite_false]
  have sP : ∀ t, t < k → (t = k - 1 ∨ (t < k - 3 ∧ t % 2 = 0)) → s (f t) = !b := by
    intro t ht hP
    rcases (by omega : t = 0 ∨ (0 < t ∧ t < k - 3 ∧ t % 2 = 0) ∨ t = k - 1) with rfl | h | rfl
    · rw [fR0]; exact hy
    · rw [fR1 t h.1 h.2.1 h.2.2]; exact (hA _ (by omega)).1
    · rw [fR5]; exact hy'
  have sN : ∀ t, t < k → ¬ (t = k - 1 ∨ (t < k - 3 ∧ t % 2 = 0)) → s (f t) = b := by
    intro t ht hP
    rcases (by omega : (t < k - 3 ∧ t % 2 = 1) ∨ t = k - 3 ∨ t = k - 2) with h | rfl | rfl
    · rw [fR2 t h.1 h.2]; exact (hB _ (by omega)).1
    · rw [fR3]; exact hz
    · rw [fR4]; exact hz'
  have hp : IsPathFn S k f y y' :=
    { pos := by omega
      start := fR0
      stop := fR5
      adj := fun t ht => by
        rcases (by omega : t = k - 3 ∨ t ≠ k - 3) with rfl | h3
        · rw [fR3, show k - 3 + 1 = k - 2 by omega, fR4]; exact hzz
        · have hd : s (f t) ≠ s (f (t + 1)) := by
            rcases (by omega : ((t = k - 1 ∨ (t < k - 3 ∧ t % 2 = 0)) ∧
                ¬ (t + 1 = k - 1 ∨ (t + 1 < k - 3 ∧ (t + 1) % 2 = 0))) ∨
                (¬ (t = k - 1 ∨ (t < k - 3 ∧ t % 2 = 0)) ∧
                (t + 1 = k - 1 ∨ (t + 1 < k - 3 ∧ (t + 1) % 2 = 0)))) with h | h
            · rw [sP t (by omega) h.1, sN (t + 1) ht h.2]; exact hnb
            · rw [sN t (by omega) h.1, sP (t + 1) ht h.2]; exact hnb.symm
          exact hcross _ _ (fun e => hd (by rw [e])) hd
      inj := fun t₁ t₂ h₁ h₂ e => by
        have hs := congrArg s e
        by_cases p1 : t₁ = k - 1 ∨ (t₁ < k - 3 ∧ t₁ % 2 = 0) <;>
          by_cases p2 : t₂ = k - 1 ∨ (t₂ < k - 3 ∧ t₂ % 2 = 0)
        · rcases (by omega : t₁ = 0 ∨ (0 < t₁ ∧ t₁ < k - 3 ∧ t₁ % 2 = 0) ∨ t₁ = k - 1) with
            rfl | a1 | rfl <;>
          rcases (by omega : t₂ = 0 ∨ (0 < t₂ ∧ t₂ < k - 3 ∧ t₂ % 2 = 0) ∨ t₂ = k - 1) with
            rfl | a2 | rfl
          · rfl
          · rw [fR0, fR1 _ a2.1 a2.2.1 a2.2.2] at e; exact absurd e.symm (hA _ (by omega)).2.1
          · rw [fR0, fR5] at e; exact absurd e hyy
          · rw [fR1 _ a1.1 a1.2.1 a1.2.2, fR0] at e; exact absurd e (hA _ (by omega)).2.1
          · rw [fR1 _ a1.1 a1.2.1 a1.2.2, fR1 _ a2.1 a2.2.1 a2.2.2] at e
            have := hAi _ _ (by omega) (by omega) e
            omega
          · rw [fR1 _ a1.1 a1.2.1 a1.2.2, fR5] at e; exact absurd e (hA _ (by omega)).2.2
          · rw [fR5, fR0] at e; exact absurd e.symm hyy
          · rw [fR5, fR1 _ a2.1 a2.2.1 a2.2.2] at e; exact absurd e.symm (hA _ (by omega)).2.2
          · rfl
        · rw [sP t₁ h₁ p1, sN t₂ h₂ p2] at hs; exact absurd hs hnb
        · rw [sN t₁ h₁ p1, sP t₂ h₂ p2] at hs; exact absurd hs.symm hnb
        · rcases (by omega : (t₁ < k - 3 ∧ t₁ % 2 = 1) ∨ t₁ = k - 3 ∨ t₁ = k - 2) with
            a1 | rfl | rfl <;>
          rcases (by omega : (t₂ < k - 3 ∧ t₂ % 2 = 1) ∨ t₂ = k - 3 ∨ t₂ = k - 2) with
            a2 | rfl | rfl
          · rw [fR2 _ a1.1 a1.2, fR2 _ a2.1 a2.2] at e
            have := hBi _ _ (by omega) (by omega) e
            omega
          · rw [fR2 _ a1.1 a1.2, fR3] at e; exact absurd e (hB _ (by omega)).2.1
          · rw [fR2 _ a1.1 a1.2, fR4] at e; exact absurd e (hB _ (by omega)).2.2
          · rw [fR3, fR2 _ a2.1 a2.2] at e; exact absurd e.symm (hB _ (by omega)).2.1
          · rfl
          · rw [fR3, fR4] at e; exact absurd e hzz.ne
          · rw [fR4, fR2 _ a2.1 a2.2] at e; exact absurd e.symm (hB _ (by omega)).2.2
          · rw [fR4, fR3] at e; exact absurd e.symm hzz.ne
          · rfl }
  have : (step k S).Adj y y' := Or.inr ⟨hyy, hp.hasKPath⟩
  rwa [hst] at this
