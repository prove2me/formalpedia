-- Prove2me | solution 1 for ElliottHalberstam.largeConductorBound_iff_tail
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:30:05.635202+00:00
-- url     : https://prove2.me/submissions/8d9cb5a9-1681-4acf-9003-02ee270b0c0f

import Mathlib
import Definitions.hex_40.hex_a3.Def_EH_LargeConductor
import Theorems.hex_a6.hex_35.Thm_ElliottHalberstam_bombieriVinogradovPsi
import Theorems.hex_a4.hex_b4.Thm_ElliottHalberstam_ehLevelPsi_iff_primitiveCancellation
import Theorems.hex_a5.hex_ed.Thm_ElliottHalberstam_primitiveBound_iff_largeConductorBound

section
open Finset
open scoped Classical

namespace ElliottHalberstam

/-- At each fixed level the cutoff exponent can be prescribed in advance. -/
theorem ehLevelPsi_iff_largeConductor {θ B : ℝ} (hθ : θ < 1) (hB : 0 ≤ B) :
    EHLevelPsi θ ↔ ∀ A : ℝ, 0 < A → LargeConductorBound θ A B := by
  rw [ehLevelPsi_iff_primitiveCancellation hθ]
  exact ⟨fun h A hA ↦ (primitiveBound_iff_largeConductorBound hθ hA hB).mp (h A hA),
    fun h A hA ↦ (primitiveBound_iff_largeConductorBound hθ hA hB).mpr (h A hA)⟩

/-- A check in the known range, with no analytic hypothesis. -/
theorem largeConductor_below_half {θ A B : ℝ} (hθ : θ < 1 / 2) (hA : 0 < A) (hB : 0 ≤ B) :
    LargeConductorBound θ A B :=
  (ehLevelPsi_iff_largeConductor (by linarith : θ < 1) hB).mp
    (bombieriVinogradovPsi θ hθ) A hA

theorem ELarge_nonneg (x : ℝ) (D q : ℕ) : 0 ≤ ELarge x D q := by
  by_cases h : q = 0
  · simp [ELarge, h]
  · have : NeZero q := ⟨h⟩
    rw [ELarge, dif_neg h]
    exact Real.iSup_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

end ElliottHalberstam
end

open Finset
open scoped Classical
open ElliottHalberstam
theorem solution {σ θ A B : ℝ} (hσ : σ < 1 / 2)
    (hA : 0 < A) (hB : 0 ≤ B) :
    LargeConductorBound θ A B ↔ LargeConductorTail σ θ A B := by
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨C, hC, fun x hx ↦ ?_⟩
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ ↦ ELarge_nonneg _ _ q)) (hc x hx)
    intro q hq
    simp only [mem_Ioc, mem_Icc] at hq ⊢
    omega
  · rintro ⟨C, hC, hc⟩
    obtain ⟨K, hK, hk⟩ := largeConductor_below_half hσ hA hB
    refine ⟨K + C, by positivity, fun x hx ↦ ?_⟩
    let L := ⌊x ^ σ⌋₊
    let U := ⌊x ^ θ⌋₊
    have hd : Disjoint (Icc 1 L) (Ioc L U) := by
      rw [disjoint_left]
      intro q h₁ h₂
      exact (not_lt.mpr (mem_Icc.mp h₁).2) (mem_Ioc.mp h₂).1
    have hs : Icc 1 U ⊆ Icc 1 L ∪ Ioc L U := by
      intro q hq
      simp only [mem_union, mem_Icc, mem_Ioc] at hq ⊢
      omega
    refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦ ELarge_nonneg _ _ q)).trans ?_
    rw [sum_union hd, add_mul, add_div]
    exact add_le_add (hk x hx) (hc x hx)
