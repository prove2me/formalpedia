-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:12:14.784311+00:00
-- url     : https://prove2.me/submissions/af989210-f336-4b04-8711-838a078dafee

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Theorems.hex_fb.hex_aa.Thm_GlobalTheory_EisDist_dist_sel
import Theorems.hex_c9.hex_e7.Thm_GlobalTheory_EisDist_dist_geom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.EisDist
namespace GlobalTheory.EisDist
theorem _root_.solution (p M : ℕ) {K : Type} [Field K] (ζ : K) (hζ : IsPrimitiveRoot ζ (p * M)) (hp : 0 < p)
    (hM : 0 < M) (A a₁ a₂ d : ℤ) (X : K) :
    ∑ i₁ ∈ range p, ∑ i₂ ∈ range p,
      (if A ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)] then X * ζ ^ ((a₂ + M * i₂) * d) else 0) =
      if (p : ℤ) ∣ d then (p : K) * (if A ≡ a₁ [ZMOD M] then X * ζ ^ (a₂ * d) else 0) else 0 := by
  have hinner : ∀ i₁ ∈ range p, ∑ i₂ ∈ range p,
      (if A ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)] then X * ζ ^ ((a₂ + M * i₂) * d) else 0) =
      if A ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)] then
        X * (if (p : ℤ) ∣ d then (p : K) * ζ ^ (a₂ * d) else 0) else 0 := by
    intro i₁ _
    by_cases hc : A ≡ a₁ + M * i₁ [ZMOD ((p * M : ℕ) : ℤ)]
    · simp only [if_pos hc]
      rw [← Finset.mul_sum, dist_geom p M ζ hζ hp hM a₂ d]
    · simp only [if_neg hc, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl hinner, dist_sel p M hp hM A a₁]
  split_ifs <;> ring
end GlobalTheory.EisDist
