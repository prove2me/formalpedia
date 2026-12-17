-- Prove2me | solution 1 for Sennott1989.AvgCost.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-02T09:56:35.005161+00:00
-- url     : https://prove2.me/submissions/134d05a3-df10-482b-a3ca-fd00da2d9e09

import Mathlib
import Definitions.hex_15.hex_4d.Def_Sennott1989_AvgCost_Assumptions
import Theorems.hex_f2.hex_de.Thm_SennottDP_MarkovCost_lyapunov_criteria_z_standard
import Theorems.hex_6e.hex_87.Thm_SennottDP_MarkovCost_passage_cost_identities
import Theorems.hex_f7.hex_9e.Thm_SennottDP_MarkovCost_first_passage_identities
import Theorems.hex_e8.hex_e7.Thm_SennottDP_MarkovCost_lyapunov_return_cost_finite
import Theorems.hex_da.hex_f5.Thm_SennottDP_MarkovCost_steady_state_equations

open scoped ENNReal NNReal
open Filter Topology

theorem solution (Γ : SennottDP.MarkovCost.MC ℕ) (hΓ : Sennott1989.AvgCost.IrredErgodic Γ)
    (c : ℕ → ℝ≥0) :
    List.TFAE [Sennott1989.AvgCost.CostCondI Γ c, Sennott1989.AvgCost.CostCondII Γ c,
      Sennott1989.AvgCost.CostCondIII Γ c] := by
  classical
  obtain ⟨hirr, hpr⟩ := hΓ
  have hR : SennottDP.MarkovCost.IsPosRecClass Γ Set.univ :=
    ⟨⟨0, by ext j; simp [SennottDP.MarkovCost.commClass, hirr 0 j]⟩, fun j _ => hpr j⟩
  have hm : ∀ i, SennottDP.MarkovCost.meanPassage Γ {0} i < ⊤ :=
    fun i => (SennottDP.MarkovCost.first_passage_identities Γ {0} ⟨0, rfl⟩).2.2.2.2 Set.univ hR
      i trivial 0 trivial
  have hJ : SennottDP.MarkovCost.classAvgCost Γ c Set.univ =
      ∑' i, SennottDP.MarkovCost.steadyState Γ i * (c i : ℝ≥0∞) := by
    unfold SennottDP.MarkovCost.classAvgCost
    exact tsum_univ (fun j => SennottDP.MarkovCost.steadyState Γ j * (c j : ℝ≥0∞))
  tfae_have 1 → 2 := by
    intro h1 i
    have hz := (SennottDP.MarkovCost.lyapunov_criteria_z_standard Γ c).2 hirr hpr
      (hJ ▸ h1) 0
    exact (hz i).2
  tfae_have 2 → 3 := by
    intro h2
    have hid := fun i => (SennottDP.MarkovCost.passage_cost_identities Γ c {0} ⟨0, rfl⟩).2.1 i (hm i)
    let r : ℕ → ℝ≥0 := fun j => if j = 0 then 0 else (SennottDP.MarkovCost.passageCost Γ c {0} j).toNNReal
    have hsum : ∀ i, ∑' j, Γ.P i j * (r j : ℝ≥0∞) =
        ∑' j : ↥({0}ᶜ : Set ℕ), Γ.P i j * SennottDP.MarkovCost.passageCost Γ c {0} j := by
      intro i
      rw [tsum_subtype ({0}ᶜ : Set ℕ) (fun j => Γ.P i j * SennottDP.MarkovCost.passageCost Γ c {0} j)]
      congr 1
      funext j
      by_cases hj : j = 0
      · simp [hj, r]
      · rw [Set.indicator_of_mem (show j ∈ ({0}ᶜ : Set ℕ) from hj)]
        simp only [r, hj, if_false]
        rw [ENNReal.coe_toNNReal (h2 j).ne]
    refine ⟨0, r, fun i _ => ?_, fun i hi => ?_⟩
    · rw [hsum]
      exact lt_of_le_of_lt (le_add_self.trans_eq (hid i).symm) (h2 i)
    · have hi0 : i ≠ 0 := by omega
      rw [hsum, add_comm, ← hid i]
      simp only [r, hi0, if_false]
      rw [ENNReal.coe_toNNReal (h2 i).ne]
  tfae_have 3 → 1 := by
    rintro ⟨N, r, hN, hdr⟩
    obtain ⟨-, -, h00⟩ := SennottDP.MarkovCost.lyapunov_return_cost_finite Γ c 0 hm r
      (Finset.range (N + 1)) (by simp)
      (fun i hi => hN i (by simp at hi; omega)) (fun i hi => hdr i (by simp at hi; omega))
    have hJ0 := (SennottDP.MarkovCost.passage_cost_identities Γ c {0} ⟨0, rfl⟩).2.2.1
      Set.univ hR (Set.subset_univ _)
    have hπ : SennottDP.MarkovCost.steadyState Γ 0 ≤ 1 := by
      have hs := ((SennottDP.MarkovCost.steady_state_equations Γ Set.univ hR).1.2.1)
      rw [← hs]
      exact ENNReal.le_tsum (⟨0, trivial⟩ : (Set.univ : Set ℕ))
    unfold Sennott1989.AvgCost.CostCondI
    rw [← hJ, hJ0, tsum_singleton (0 : ℕ)
      (fun i => SennottDP.MarkovCost.steadyState Γ i * SennottDP.MarkovCost.passageCost Γ c {0} i)]
    exact ENNReal.mul_lt_top (lt_of_le_of_lt hπ ENNReal.one_lt_top) h00
  tfae_finish
