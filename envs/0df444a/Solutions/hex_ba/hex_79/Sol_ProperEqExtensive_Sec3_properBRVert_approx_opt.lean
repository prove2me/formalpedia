-- Prove2me | solution 1 for ProperEqExtensive.Sec3.properBRVert_approx_opt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:51:48.981681+00:00
-- url     : https://prove2.me/submissions/a8bffee5-70a8-40d9-ba1c-b5e53f7794d0

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem ip_sum_smul {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (w : (κ → ℝ) → ℝ) :
    ip u (∑ s ∈ V, w s • s) = ∑ s ∈ V, w s * ip u s := by
  unfold ip
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => by ring

theorem properBRVert_approx_opt' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) (s₀ : κ → ℝ) (hs₀ : s₀ ∈ V) :
    ip u s₀ - ε * ∑ s ∈ V, |ip u s₀ - ip u s| ≤ ip u x := by
  obtain ⟨w, hpos, hsum, hxw, hord⟩ := hx
  have hw0 : w s₀ ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun s hs => (hpos s hs).le) hs₀
  have key : ip u s₀ - ip u x = ∑ s ∈ V, w s * (ip u s₀ - ip u s) := by
    rw [hxw, ip_sum_smul]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hterm : ∀ s ∈ V, w s * (ip u s₀ - ip u s) ≤ ε * |ip u s₀ - ip u s| := by
    intro s hs
    by_cases hlt : ip u s < ip u s₀
    · have h1 : w s ≤ ε := (hord s hs s₀ hs₀ hlt).trans (by nlinarith [hpos s₀ hs₀])
      rw [abs_of_pos (sub_pos.2 hlt)]
      exact mul_le_mul_of_nonneg_right h1 (sub_pos.2 hlt).le
    · push Not at hlt
      have : w s * (ip u s₀ - ip u s) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hpos s hs).le (by linarith)
      exact this.trans (mul_nonneg hε (abs_nonneg _))
  have := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at this
  linarith

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ)) (u : κ → ℝ) (ε : ℝ)
    (hε : 0 ≤ ε) (x : κ → ℝ) (hx : IsEpsProperBRVert V u ε x) (s₀ : κ → ℝ) (hs₀ : s₀ ∈ V) :
    ip u s₀ - ε * ∑ s ∈ V, |ip u s₀ - ip u s| ≤ ip u x :=
  ProperEqExtensive.Sec3.properBRVert_approx_opt' V u ε hε x hx s₀ hs₀
