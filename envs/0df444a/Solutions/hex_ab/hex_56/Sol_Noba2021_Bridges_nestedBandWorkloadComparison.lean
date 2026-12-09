-- Prove2me | solution 1 for Noba2021.Bridges.nestedBandWorkloadComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:16:58.263086+00:00
-- url     : https://prove2.me/submissions/50880972-b591-4546-985d-04598f96846e

import Theorems.hex_db.hex_bc.Thm_Noba2021_Bridges_orderedBandPathComparison
import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b)
    (L₁ R₁ L₂ R₂ : StieltjesFunction ℝ)
    (hL₁ : L₁ c = 0) (hR₁ : R₁ c = 0) (hL₂ : L₂ c = 0) (hR₂ : R₂ c = 0)
    (h1 : ∀ t, Y t - L₁ t + R₁ t ∈ Icc 0 a)
    (h2 : ∀ t, Y t - L₂ t + R₂ t ∈ Icc 0 b)
    (hUs : L₁.measure {t | Y t - L₁ t + R₁ t < a} = 0)
    (hUq : L₂.measure {t | Y t - L₂ t + R₂ t < b} = 0)
    (hLs : R₁.measure {t | 0 < Y t - L₁ t + R₁ t} = 0)
    (hLq : R₂.measure {t | 0 < Y t - L₂ t + R₂ t} = 0) :
    ∀ t ≥ c, 0 ≤ (Y t - L₂ t + R₂ t) - (Y t - L₁ t + R₁ t) ∧
      (Y t - L₂ t + R₂ t) - (Y t - L₁ t + R₁ t) ≤ b-a := by
  intro t ht
  have hlo := Noba2021.Bridges.orderedBandPathComparison Y 0 0 a 0 b c le_rfl hab
    L₁ R₁ L₂ R₂ (by simp [hL₁,hR₁,hL₂,hR₂]) h1
    (by simpa using h2) hLs (by simpa using hUq) t ht
  let k := b-a
  let Z (v : ℝ) := Y v-k
  have h₂ (v : ℝ) : Z v - L₂ v + R₂ v ∈ Icc (-k) a := by
    have hh := h2 v
    exact ⟨by dsimp [Z]; linarith [hh.1],by dsimp [Z,k]; linarith [hh.2]⟩
  have h₁ (v : ℝ) : Z v+k-L₁ v+R₁ v ∈ Icc 0 a := by simpa [Z] using h1 v
  have hr : R₂.measure {v | -k < Z v-L₂ v+R₂ v} = 0 := by
    have he : {v | -k < Z v-L₂ v+R₂ v} = {v | 0 < Y v-L₂ v+R₂ v} := by
      ext v
      change -k < Y v-k-L₂ v+R₂ v ↔ 0 < Y v-L₂ v+R₂ v
      constructor <;> intro hh <;> linarith
    rwa [he]
  have hU : L₁.measure {v | Z v+k-L₁ v+R₁ v < a} = 0 := by simpa [Z] using hUs
  have hhi := Noba2021.Bridges.orderedBandPathComparison Z k (-k) a 0 a c
    (neg_nonpos.mpr (sub_nonneg.mpr hab)) le_rfl L₂ R₂ L₁ R₁
    (by simpa [hL₁,hR₁,hL₂,hR₂,k] using sub_nonneg.mpr hab) h₂ h₁ hr hU t ht
  simp only [add_zero] at hlo
  dsimp [Z,k] at hhi
  exact ⟨sub_nonneg.mpr hlo,by linarith⟩
