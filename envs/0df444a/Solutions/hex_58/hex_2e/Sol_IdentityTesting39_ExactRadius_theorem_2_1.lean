-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:20:19.99293+00:00
-- url     : https://prove2.me/submissions/49d84ff0-8321-4298-8fd7-6eeedb4555d2

import Theorems.hex_f3.hex_ca.Thm_IdentityTesting39_ExactRadius_eq_3_scaling
import Theorems.hex_bb.hex_b0.Thm_IdentityTesting39_ExactRadius_eq_4_baseline
import Theorems.hex_ce.hex_f7.Thm_IdentityTesting39_ExactRadius_sec6_4_large_atom
import Theorems.hex_ec.hex_61.Thm_IdentityTesting39_ExactRadius_diffuse_case
import Theorems.hex_a7.hex_32.Thm_IdentityTesting39_ExactRadius_soc_claim

open IdentityTesting39.ExactRadius

theorem solution :
    ∃ c C K : ℝ, 0 < c ∧ 0 < C ∧ 0 < K ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (ε : ℝ) (i₀ : ι),
      ProbabilityVector q → StrictRadius q ε → Largest q i₀ →
      (admissibleSizes q ε).Nonempty ∧
      (q i₀ < 1 → (rootSet q ε i₀).Nonempty) ∧
      c*sampleRoot q ε i₀ ≤ (sampleComplexity q ε : ℝ) ∧
      (sampleComplexity q ε : ℝ) ≤ C*sampleRoot q ε i₀ ∧
      ∀ n : ℝ, 0 < n → ∀ B : Branch ι, Applicable q ε i₀ B → SOCClaim K q ε n B := by
  obtain ⟨c1, C1, hc1, hC1, h4⟩ := eq_4_baseline
  obtain ⟨c2, C2, hc2, hC2, h64⟩ := sec6_4_large_atom
  obtain ⟨c3, C3, hc3, hC3, hdf⟩ := diffuse_case
  obtain ⟨K, hK, hsoc⟩ := soc_claim
  refine ⟨min c1 (min c2 c3), max C1 (max C2 C3), K, by positivity,
    lt_of_lt_of_le hC1 (le_max_left _ _), hK, ?_⟩
  intro ι _ _ q ε i₀ hq hε hL
  have hε0 : 0 < ε := hε.1
  have hle1 : q i₀ ≤ 1 := by
    have h := hq.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => hq.1 i) (Finset.mem_univ i₀)
  have hcle1 : min c1 (min c2 c3) ≤ c1 := min_le_left _ _
  have hcle2 : min c1 (min c2 c3) ≤ c2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hcle3 : min c1 (min c2 c3) ≤ c3 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hCle1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
  have hCle2 : C2 ≤ max C1 (max C2 C3) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCle3 : C3 ≤ max C1 (max C2 C3) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hsocK : ∀ n : ℝ, 0 < n → ∀ B : Branch ι, Applicable q ε i₀ B → SOCClaim K q ε n B :=
    hsoc ι q ε i₀ hq hε hL
  rcases eq_or_lt_of_le hle1 with h1 | h1
  · -- point mass
    have hR : sampleRoot q ε i₀ = 1/ε := by simp [sampleRoot, h1]
    obtain ⟨hlow, hpm⟩ := h4 ι q ε hq hε
    obtain ⟨hne, hup⟩ := hpm ⟨i₀, h1⟩
    have hmem : sampleComplexity q ε ∈ admissibleSizes q ε := Nat.sInf_mem hne
    have hl := hlow _ hmem
    refine ⟨hne, fun h => absurd h1 (ne_of_lt h), ?_, ?_, hsocK⟩
    · rw [hR]
      calc min c1 (min c2 c3) * (1/ε) ≤ c1 * (1/ε) :=
            mul_le_mul_of_nonneg_right hcle1 (by positivity)
        _ = c1/ε := by ring
        _ ≤ _ := hl
    · rw [hR]
      calc (sampleComplexity q ε : ℝ) ≤ C1/ε := hup
        _ = C1 * (1/ε) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCle1 (by positivity)
  · obtain ⟨hleast, hRpos⟩ := eq_3_scaling.2.2 ι q ε i₀ hq hε hL h1
    have hroot : (rootSet q ε i₀).Nonempty := ⟨_, hleast.1⟩
    by_cases h8 : q i₀ < 1/8
    · obtain ⟨hlow, hne, hup⟩ := hdf ι q ε i₀ hq hε hL h8
      have hmem : sampleComplexity q ε ∈ admissibleSizes q ε := Nat.sInf_mem hne
      refine ⟨hne, fun _ => hroot, ?_, ?_, hsocK⟩
      · exact le_trans (mul_le_mul_of_nonneg_right hcle3 hRpos.le) (hlow _ hmem)
      · exact le_trans hup (mul_le_mul_of_nonneg_right hCle3 hRpos.le)
    · obtain ⟨hlow, hne, hup⟩ := h64 ι q ε i₀ hq hε hL (le_of_not_gt h8) h1
      have hmem : sampleComplexity q ε ∈ admissibleSizes q ε := Nat.sInf_mem hne
      refine ⟨hne, fun _ => hroot, ?_, ?_, hsocK⟩
      · exact le_trans (mul_le_mul_of_nonneg_right hcle2 hRpos.le) (hlow _ hmem)
      · exact le_trans hup (mul_le_mul_of_nonneg_right hCle2 hRpos.le)
