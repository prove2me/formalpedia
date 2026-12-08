-- Prove2me | solution 1 for HKOT23.FiniteSampler.word_displacement_comparison
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T19:11:53.900475+00:00
-- url     : https://prove2.me/submissions/483da50f-cefa-4ada-bb48-78a523d63685

import Mathlib

set_option autoImplicit false
set_option linter.all false

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private def wordAction (gates : List (E →ₗᵢ[ℂ] E)) (x : E) : E :=
  gates.foldr (fun g y => g y) x

private theorem word_displacement (gates : List (E →ₗᵢ[ℂ] E)) (x : E) (D : ℝ)
    (hD : ∀ g ∈ gates, ‖g x - x‖ ≤ D) :
    ‖wordAction gates x - x‖ ≤ gates.length * D := by
  induction gates with
  | nil => simp [wordAction]
  | cons g gates ih =>
      have htail := ih fun f hf => hD f (List.mem_cons_of_mem _ hf)
      have hg := hD g (by simp)
      change ‖g (wordAction gates x) - x‖ ≤ ((g :: gates).length:ℝ) * D
      calc
        ‖g (wordAction gates x) - x‖ =
            ‖g (wordAction gates x) - g x + (g x-x)‖ := by congr 1; abel
        _ ≤ ‖g (wordAction gates x) - g x‖ + ‖g x-x‖ := norm_add_le _ _
        _ ≤ gates.length*D + D := by
          rw [← map_sub, LinearIsometry.norm_map]
          exact add_le_add htail hg
        _ = _ := by simp [Nat.cast_add]; ring

/-- A decomposition of a zero Haar-average action into a finite weighted average
    suffices for comparison, as long as each constituent admits a short gate word. -/
theorem solution {ι : Type*} [Fintype ι] (gates : Finset (E →ₗᵢ[ℂ] E))
    (x : E) (weight : ι → ℝ) (u : ι → E →ₗᵢ[ℂ] E)
    (D ε : ℝ) (L : ℕ) (hD : 0 ≤ D)
    (hw : ∀ i, 0 ≤ weight i) (hs : ∑ i, weight i = 1)
    (hzero : ∑ i, (weight i:ℂ) • u i x = 0)
    (happrox : ∀ i, ∃ word : List (E →ₗᵢ[ℂ] E),
      word.length ≤ L ∧ (∀ g ∈ word, g ∈ gates) ∧ ‖u i x - word.foldr (fun g y => g y) x‖ ≤ ε)
    (hmove : ∀ g ∈ gates, ‖g x - x‖ ≤ D) :
    ‖x‖ ≤ ε + L*D := by
  have hdisp (i : ι) : ‖u i x-x‖ ≤ ε + L*D := by
    obtain ⟨word, hlen, hmem, hε⟩ := happrox i
    calc
      ‖u i x-x‖ = ‖u i x - wordAction word x + (wordAction word x-x)‖ := by congr 1; abel
      _ ≤ ‖u i x - wordAction word x‖ + ‖wordAction word x-x‖ := norm_add_le _ _
      _ ≤ ε + L*D := add_le_add hε
        ((word_displacement word x D fun g hg => hmove g (hmem g hg)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hD))
  have hsum : ∑ i, (weight i:ℂ) • (u i x - x) = -x := by
    simp only [smul_sub,Finset.sum_sub_distrib,hzero,zero_sub,← Finset.sum_smul,← Complex.ofReal_sum,
      hs,Complex.ofReal_one,one_smul]
  calc
    ‖x‖ = ‖∑ i, (weight i:ℂ) • (u i x-x)‖ := by rw [hsum,norm_neg]
    _ ≤ ∑ i, ‖(weight i:ℂ) • (u i x-x)‖ := norm_sum_le _ _
    _ ≤ ∑ i, weight i*(ε+L*D) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (hw i)]
      exact mul_le_mul_of_nonneg_left (hdisp i) (hw i)
    _ = ε+L*D := by rw [← Finset.sum_mul,hs,one_mul]

end
