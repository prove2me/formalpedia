-- Prove2me | solution 1 for GlobalTheory.EisDist.dist_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:38.001723+00:00
-- url     : https://prove2.me/submissions/181972ca-c61d-49b9-84f8-facfd562c508

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EisFDistribution
import Theorems.hex_a5.hex_2b.Thm_GlobalTheory_EisDist_dist_reindex
import Theorems.hex_8e.hex_54.Thm_GlobalTheory_EisDist_dist_term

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
theorem _root_.solution (p M j : ℕ) (hp : 0 < p) {K : Type} [Field K] [CharZero K] (ζ : K)
    (hζ : IsPrimitiveRoot ζ (p * M)) (hM : 0 < M) (hj : 1 ≤ j) (a₁ a₂ : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ∑ i₁ ∈ range p, ∑ i₂ ∈ range p, coefPos j (p * M) ζ (a₁ + M * i₁) (a₂ + M * i₂) n =
      (p : K) ^ ((2 : ℤ) - j) * (if p ∣ n then coefPos j M (ζ ^ p) a₁ a₂ (n / p) else 0) := by
  rw [← dist_reindex p M j hp ζ hM hj a₁ a₂ n hn]
  simp only [coefPos]
  have hswap : ∀ F : ℕ → ℕ → ℕ → K, ∑ i₁ ∈ range p, ∑ i₂ ∈ range p, ∑ d ∈ n.divisors, F i₁ i₂ d =
      ∑ d ∈ n.divisors, ∑ i₁ ∈ range p, ∑ i₂ ∈ range p, F i₁ i₂ d := by
    intro F
    calc _ = ∑ i₁ ∈ range p, ∑ d ∈ n.divisors, ∑ i₂ ∈ range p, F i₁ i₂ d :=
          Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  refine (hswap _).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [Finset.sum_sub_distrib]
  have h2 : ∀ i₂ : ℕ, ζ ^ (-((a₂ + M * i₂) * (d : ℤ))) = ζ ^ ((a₂ + M * i₂) * (-(d : ℤ))) :=
    fun i₂ => by rw [mul_neg]
  simp only [h2]
  rw [dist_term p M ζ hζ hp hM _ a₁ a₂ (d : ℤ), dist_term p M ζ hζ hp hM _ a₁ a₂ (-(d : ℤ))]
  simp only [dvd_neg, mul_neg]
  split_ifs <;> ring
end GlobalTheory.EisDist
