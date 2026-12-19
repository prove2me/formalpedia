-- Prove2me | solution 1 for Gabric2026.lem_center_spacing
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:45:05.493781+00:00
-- url     : https://prove2.me/submissions/48da72bd-bd96-464b-8789-902d5959fffc

import Mathlib
import Definitions.hex_27.hex_8f.Def_Gabric2026_Defs

open Gabric2026

theorem P4GCS_refl {α : Type*} (w : List α) (i ℓ : ℕ) (hw : i + ℓ ≤ w.length)
    (hp : ((w.drop i).take ℓ).reverse = (w.drop i).take ℓ) :
    ∀ x, i ≤ x → x < i + ℓ → w[x]? = w[2 * i + ℓ - 1 - x]? := by
  intro x hx1 hx2
  set u := (w.drop i).take ℓ with hu
  have hlen : u.length = ℓ := by simp [hu]; omega
  have key : ∀ j, j < ℓ → u[j]? = w[i + j]? := by
    intro j hj
    simp [hu, List.getElem?_take, hj, List.getElem?_drop]
  have h1 := key (x - i) (by omega)
  have h2 := key (ℓ - 1 - (x - i)) (by omega)
  have h3 : u.reverse[x - i]? = u[ℓ - 1 - (x - i)]? := by
    rw [List.getElem?_reverse (by omega), hlen]
  rw [hp] at h3
  rw [h1, h2] at h3
  have e1 : i + (x - i) = x := by omega
  have e2 : i + (ℓ - 1 - (x - i)) = 2 * i + ℓ - 1 - x := by omega
  rw [e1, e2] at h3
  exact h3

theorem P4GCS_per_le_len {α : Type*} [DecidableEq α] (u : List α) : per u ≤ u.length := by
  unfold per
  exact Nat.sInf_le ⟨le_refl _, Or.inr rfl⟩

theorem P4GCS_per_le {α : Type*} [DecidableEq α] (u : List α) (d : ℕ) (hd : d ≤ u.length)
    (hP : HasPeriod u d) : per u ≤ d := by
  unfold per
  exact Nat.sInf_le ⟨hd, Or.inl hP⟩

theorem solution {α : Type*} [DecidableEq α] (w : List α) (i₁ ℓ₁ i₂ ℓ₂ : ℕ)
    (h₁ : 0 < ℓ₁) (h₂ : 0 < ℓ₂) (hw₁ : i₁ + ℓ₁ ≤ w.length) (hw₂ : i₂ + ℓ₂ ≤ w.length)
    (hp₁ : ((w.drop i₁).take ℓ₁).reverse = (w.drop i₁).take ℓ₁)
    (hp₂ : ((w.drop i₂).take ℓ₂).reverse = (w.drop i₂).take ℓ₂)
    (hne : 2 * i₁ + ℓ₁ ≠ 2 * i₂ + ℓ₂) (hle : ℓ₁ ≤ ℓ₂) :
    (per ((w.drop i₁).take ℓ₁) : ℤ) ≤ |((2 * i₁ + ℓ₁ : ℕ) : ℤ) - ((2 * i₂ + ℓ₂ : ℕ) : ℤ)| := by
  set u := (w.drop i₁).take ℓ₁ with hu
  have hlen : u.length = ℓ₁ := by simp [hu]; omega
  have r1 := P4GCS_refl w i₁ ℓ₁ hw₁ hp₁
  have r2 := P4GCS_refl w i₂ ℓ₂ hw₂ hp₂
  have key : ∀ j, j < ℓ₁ → u[j]? = w[i₁ + j]? := by
    intro j hj
    simp [hu, List.getElem?_take, hj, List.getElem?_drop]
  -- d as a natural number
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = |((2 * i₁ + ℓ₁ : ℕ) : ℤ) - ((2 * i₂ + ℓ₂ : ℕ) : ℤ)| :=
    ⟨_, Int.natCast_natAbs _⟩
  rw [← hd]
  have hdpos : 0 < d := by
    have : (0 : ℤ) < d := by rw [hd]; apply abs_pos.2; push_cast; omega
    exact_mod_cast this
  have hdcases : (2 * i₂ + ℓ₂ = 2 * i₁ + ℓ₁ + d) ∨ (2 * i₁ + ℓ₁ = 2 * i₂ + ℓ₂ + d) := by
    rcases le_total (2 * i₁ + ℓ₁) (2 * i₂ + ℓ₂) with h | h
    · left
      have : (d : ℤ) = ((2 * i₂ + ℓ₂ : ℕ) : ℤ) - ((2 * i₁ + ℓ₁ : ℕ) : ℤ) := by
        rw [hd, abs_sub_comm, abs_of_nonneg (by push_cast; omega)]
      omega
    · right
      have : (d : ℤ) = ((2 * i₁ + ℓ₁ : ℕ) : ℤ) - ((2 * i₂ + ℓ₂ : ℕ) : ℤ) := by
        rw [hd, abs_of_nonneg (by push_cast; omega)]
      omega
  by_cases hdl : ℓ₁ ≤ d
  · have := P4GCS_per_le_len u
    rw [hlen] at this
    exact_mod_cast this.trans hdl
  push Not at hdl
  have hP : HasPeriod u d := by
    refine ⟨hdpos, ?_⟩
    intro t ht
    rw [hlen] at ht
    rw [key t (by omega), key (t + d) ht]
    rcases hdcases with hc | hc
    · -- u₂ centre to the right: w[x+d] = w[c₂-1-(x+d)] = w[c₁-1-x] = w[x]
      have a := r2 (i₁ + (t + d)) (by omega) (by omega)
      have b := r1 (i₁ + t) (by omega) (by omega)
      have e : 2 * i₂ + ℓ₂ - 1 - (i₁ + (t + d)) = 2 * i₁ + ℓ₁ - 1 - (i₁ + t) := by omega
      rw [a, e, ← b]
    · have a := r2 (i₁ + t) (by omega) (by omega)
      have b := r1 (i₁ + (t + d)) (by omega) (by omega)
      have e : 2 * i₂ + ℓ₂ - 1 - (i₁ + t) = 2 * i₁ + ℓ₁ - 1 - (i₁ + (t + d)) := by omega
      rw [a, e, ← b]
  exact_mod_cast P4GCS_per_le u d (by omega) hP
