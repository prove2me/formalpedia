-- Prove2me | solution 1 for FoundationsML.MultiClass.convex_hull_sloppy_cover_number_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:14:15.783102+00:00
-- url     : https://prove2.me/submissions/143ba40e-589b-4deb-9831-548a7770bec7

import Mathlib
import Theorems.hex_aa.hex_6b.Thm_FoundationsML_MultiClass_adaboost_real_convex_hull_sloppy_cover
import Theorems.hex_d9.hex_c3.Thm_FoundationsML_MultiClass_haussler_long_cover_size_bound

open Finset in
theorem solution {X : Type*} (m d N : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) (S : Fin m → X)
    (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (H : Set (X → ℝ))
    (hHb : ∀ h ∈ H, ∀ x, -1 ≤ h x ∧ h x ≤ 1) (Hc : Finset (X → ℝ)) (hHc : ↑Hc ⊆ H)
    (hcard : (Hc.card : ℝ) ≤ ∑ i ∈ range (d + 1), (m.choose i : ℝ) * (1 / θ) ^ i)
    (hcov : ∀ h ∈ H, ∃ c ∈ Hc, ∀ i, |h (S i) - c (S i)| ≤ θ) :
    ∃ C : Finset (Fin m → ℝ), (C.card : ℝ) ≤ (Real.exp 1 * m / (θ * d)) ^ (d * N) ∧
      ∀ (n : ℕ) (h : Fin n → X → ℝ) (α : Fin n → ℝ), (∀ j, h j ∈ H) → (∀ j, 0 ≤ α j) →
        ∑ j, α j = 1 → ∃ g ∈ C,
          ((univ.filter fun i => 2 * θ < |∑ j, α j * h j (S i) - g i|).card : ℝ) / m ≤
            2 * Real.exp (-(N * θ ^ 2 / 2)) := by
  classical
  let avg : (Fin N → Hc) → (Fin m → ℝ) := fun v i => (1 / (N : ℝ)) * ∑ k, (v k : X → ℝ) (S i)
  refine ⟨univ.image avg, ?_, ?_⟩
  · have hHL := FoundationsML.MultiClass.haussler_long_cover_size_bound m d hd hdm θ hθ0 hθ1
    calc ((univ.image avg).card : ℝ) ≤ ((univ : Finset (Fin N → Hc)).card : ℝ) := by
          exact_mod_cast card_image_le
      _ = (Hc.card : ℝ) ^ N := by simp
      _ ≤ (∑ i ∈ range (d + 1), (m.choose i : ℝ) * (1 / θ) ^ i) ^ N :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hcard N
      _ ≤ ((Real.exp 1 * m / (θ * d)) ^ d) ^ N :=
          pow_le_pow_left₀ (sum_nonneg fun i _ => by positivity) hHL N
      _ = (Real.exp 1 * m / (θ * d)) ^ (d * N) := by rw [pow_mul]
  · intro n h α hH hα0 hα1
    obtain ⟨v, hv⟩ := FoundationsML.MultiClass.adaboost_real_convex_hull_sloppy_cover
      (M := Hc) m N S θ hθ0 h α hα0 hα1 (fun c => (c : X → ℝ))
      (fun c x => hHb c (hHc c.2) x)
      (fun j => by
        obtain ⟨c, hc, hc'⟩ := hcov (h j) (hH j)
        exact ⟨⟨c, hc⟩, hc'⟩)
    exact ⟨avg v, mem_image_of_mem _ (mem_univ _), hv⟩
