-- Prove2me | solution 1 for TestingEstimation.Dense.label_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:43:01.119738+00:00
-- url     : https://prove2.me/submissions/43672e4b-b80a-4bc3-adac-7a2da234b25e

import Theorems.hex_44.hex_8f.Thm_TestingEstimation_Dense_penalized_minimum
import Theorems.hex_9b.hex_18.Thm_TestingEstimation_Dense_counting
import Theorems.hex_9d.hex_a7.Thm_TestingEstimation_Dense_label_encoding

open TestingEstimation.Dense

theorem solution {a n : ℕ} (hn : 4*(a+2) ≤ n)
    (P : Property) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ (1:ℝ)/3)
    (f : Rule (a+2)) (hf : SymmetricRule f) (hN2 : CanonicalGuarantees P τ n f)
    (γ : ℝ) (hγ : 0 < γ) (hγ' : γ < 1) (G : Graph n) :
    minimumEnergy f G ≤ labelMinimum f γ G ∧
    labelMinimum f γ G ≤ minimumEnergy f G + (1 + 4*(Nat.choose (a+2) 2 : ℝ))*γ ∧
    IsLeast (Set.range (fun z : Fin n → Label a γ => energy f G (decoded f γ G z)))
      (labelMinimum f γ G) ∧
    ((P.graphs n).Nonempty →
      distance P G - τ ≤ labelMinimum f γ G ∧
      labelMinimum f γ G ≤ distance P G + 2*τ +
        (1 + 4*(Nat.choose (a+2) 2 : ℝ))*γ) := by
  classical
  obtain ⟨_, hLeast, _, hdist⟩ :=
    penalized_minimum (s := a+2) (n := n) (by omega) (by omega) P τ hτ hτ' f hf hN2 G

  have hfin : (Set.range (fun z : Fin n → Label a γ => energy f G (decoded f γ G z))).Finite :=
    Set.finite_range _
  have hne : (Set.range (fun z : Fin n → Label a γ => energy f G (decoded f γ G z))).Nonempty :=
    Set.range_nonempty _
  have hLab : IsLeast (Set.range (fun z : Fin n → Label a γ => energy f G (decoded f γ G z)))
      (labelMinimum f γ G) := by
    refine ⟨hne.csInf_mem hfin, ?_⟩
    intro x hx
    exact csInf_le hfin.bddBelow hx
  have h1 : minimumEnergy f G ≤ labelMinimum f γ G := by
    obtain ⟨z, hz⟩ := hLab.1
    rw [← hz]
    exact hLeast.2 ⟨_, rfl⟩
  have hK : (0:ℝ) ≤ 1 + 4*(Nat.choose (a+2) 2 : ℝ) := by positivity
  have h2 : labelMinimum f γ G ≤ minimumEnergy f G + (1 + 4*(Nat.choose (a+2) 2 : ℝ))*γ := by
    obtain ⟨H, hH⟩ := hLeast.1
    obtain ⟨⟨z, hz⟩, _, _⟩ := label_encoding (by omega) f hf γ hγ hγ' G H
    have hc := (counting hn f hf G H (decoded f γ G z)).2
    have hle : labelMinimum f γ G ≤ energy f G (decoded f γ G z) := hLab.2 ⟨z, rfl⟩
    have := abs_le.mp hc
    have hmul : (1 + 4*(Nat.choose (a+2) 2 : ℝ)) *
        correlation (tests f G) (values H - values (decoded f γ G z)) ≤
        (1 + 4*(Nat.choose (a+2) 2 : ℝ)) * γ := mul_le_mul_of_nonneg_left hz hK
    rw [hH] at this
    linarith [this.1]
  refine ⟨h1, h2, hLab, ?_⟩
  intro hP
  obtain ⟨hd1, hd2⟩ := hdist hP
  constructor <;> linarith
