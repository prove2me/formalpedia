-- Prove2me | solution 1 for MetricTesting.Characterization.completion_violation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:50:55.586471+00:00
-- url     : https://prove2.me/submissions/729d9875-ee57-492c-904a-7b936725f4ee

import Definitions.hex_0c.hex_54.Def_MetricTesting_Characterization_moduli

set_option autoImplicit false

noncomputable section

open MetricTesting.Characterization

attribute [local instance] Classical.propDecidable Classical.decEq

namespace M378B

theorem card_supersets_le {n : ℕ} (k : ℕ) (e : Finset (Fin n)) (he : e.card = 2) :
    ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).filter (fun S => e ⊆ S)).card ≤
      Nat.choose (n - 2) (k - 2) := by
  have hc : ((Finset.univ : Finset (Fin n)) \ e).card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, he]
  rw [← hc, ← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun S => S \ e)
  · intro S hS
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
    rw [Finset.card_sdiff_of_subset hS.2, hS.1.2, he]
  · intro S hS S' hS' h
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hS hS'
    simp only at h
    rw [← Finset.sdiff_union_of_subset hS.2, ← Finset.sdiff_union_of_subset hS'.2, h]

theorem choose_identity (n k : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    n ^ 2 * Nat.choose (n - 2) (k - 2) ≤ 4 * Nat.choose k 2 * Nat.choose n k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have e1 := Nat.add_one_mul_choose_eq (m + 1) (j + 1)
  have e2 := Nat.add_one_mul_choose_eq m j
  have e3 := Nat.add_one_mul_choose_eq (j + 1) 1
  simp only [Nat.choose_one_right] at e3
  -- (m+2)(m+1) C(m,j) = C(m+2,j+2)(j+2)(j+1); C(j+2,2)*2 = (j+2)(j+1)
  have key : (m + 2) * (m + 1) * Nat.choose m j =
      Nat.choose (m + 2) (j + 2) * ((j + 2) * (j + 1)) := by
    calc (m + 2) * (m + 1) * Nat.choose m j = (m + 2) * ((m + 1) * Nat.choose m j) := by ring
      _ = (m + 2) * (Nat.choose (m + 1) (j + 1) * (j + 1)) := by rw [e2]
      _ = ((m + 2) * Nat.choose (m + 1) (j + 1)) * (j + 1) := by ring
      _ = Nat.choose (m + 2) (j + 2) * (j + 2) * (j + 1) := by rw [e1]
      _ = _ := by ring
  have hc2 : Nat.choose (j + 2) 2 * 2 = (j + 2) * (j + 1) := by rw [← e3]
  have h4 : 4 * Nat.choose (j + 2) 2 * Nat.choose (m + 2) (j + 2) =
      2 * ((m + 2) * (m + 1) * Nat.choose m j) := by
    rw [key, ← hc2]; ring
  rw [h4]
  have : (m + 2) ^ 2 ≤ 2 * ((m + 2) * (m + 1)) := by nlinarith
  calc (m + 2) ^ 2 * Nat.choose m j ≤ 2 * ((m + 2) * (m + 1)) * Nat.choose m j :=
        Nat.mul_le_mul_right _ this
    _ = _ := by ring

end M378B

open M378B in
theorem solution (F : LocalData) (hP : TargetsNonempty F)
    (n : ℕ) (hn : F.k ≤ n) (A : PartialArray F.values n)
    (hA : LocallyConsistent F A) (D : Array F.values n) (hD : Completes A D)
    (θ : ℝ) (hH : (Holes A).card ≤ θ * (n : ℝ)^2) :
    violationDensity F D ≤ 4 * (Nat.choose F.k 2 : ℝ) * θ := by
  have hk2 := F.arity
  -- every violation contains a hole
  have hsub : Violations F D ⊆ (Holes A).biUnion (fun e =>
      (Finset.powersetCard F.k (Finset.univ : Finset (Fin n))).filter (fun S => e.1 ⊆ S)) := by
    intro S hS
    simp only [Violations, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hSk, f, hfS, hf⟩ := hS
    have : ∃ e : Edge F.k, A (edgeMap f e) = none := by
      by_contra hcon
      push Not at hcon
      apply hf
      apply hA f
      intro e
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp (hcon e)
      rw [hv]
      exact congrArg some (hD _ _ hv).symm
    obtain ⟨e, he⟩ := this
    rw [Finset.mem_biUnion]
    refine ⟨edgeMap f e, ?_, ?_⟩
    · simp [Holes, he]
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, hSk⟩, ?_⟩
      rw [← hfS]
      exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hcard : (Violations F D).card ≤ (Holes A).card * Nat.choose (n - 2) (F.k - 2) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun e _ => card_supersets_le F.k e.1 e.2
  have hid := choose_identity n F.k hk2 hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hθ : 0 ≤ θ := by
    have : (0 : ℝ) ≤ θ * (n : ℝ) ^ 2 := le_trans (Nat.cast_nonneg _) hH
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hCpos : (0 : ℝ) < (Nat.choose n F.k : ℝ) := by exact_mod_cast Nat.choose_pos hn
  unfold violationDensity
  rw [div_le_iff₀ hCpos]
  have hcardR : ((Violations F D).card : ℝ) ≤
      ((Holes A).card : ℝ) * (Nat.choose (n - 2) (F.k - 2) : ℝ) := by exact_mod_cast hcard
  have hidR : (n : ℝ) ^ 2 * (Nat.choose (n - 2) (F.k - 2) : ℝ) ≤
      4 * (Nat.choose F.k 2 : ℝ) * (Nat.choose n F.k : ℝ) := by exact_mod_cast hid
  have hC2 : (0 : ℝ) ≤ (Nat.choose (n - 2) (F.k - 2) : ℝ) := Nat.cast_nonneg _
  calc ((Violations F D).card : ℝ) ≤
      ((Holes A).card : ℝ) * (Nat.choose (n - 2) (F.k - 2) : ℝ) := hcardR
    _ ≤ θ * (n : ℝ) ^ 2 * (Nat.choose (n - 2) (F.k - 2) : ℝ) :=
        mul_le_mul_of_nonneg_right hH hC2
    _ = θ * ((n : ℝ) ^ 2 * (Nat.choose (n - 2) (F.k - 2) : ℝ)) := by ring
    _ ≤ θ * (4 * (Nat.choose F.k 2 : ℝ) * (Nat.choose n F.k : ℝ)) :=
        mul_le_mul_of_nonneg_left hidR hθ
    _ = _ := by ring
