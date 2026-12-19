-- Prove2me | solution 1 for MultidimBFM.cd_cap_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:17:42.246192+00:00
-- url     : https://prove2.me/submissions/a061030b-53ff-4e41-af24-ab67baca5036

import Mathlib
import Definitions.hex_2e.hex_d0.Def_CompDesignBFM_IsXOS
import Definitions.hex_89.hex_f4.Def_MultidimBFM_OracleMechs

open Finset MultidimBFM

theorem solution {n k : ℕ} (owner : Fin n → Fin k) (c : Profile n k)
    (hc : ∀ i, IsCostFn owner i (c i)) (v : Finset (Fin n) → ℝ)
    (B κ Val : ℝ) (hB : 0 ≤ B) (hκ : 0 < κ) (A S : Finset (Fin n))
    (hS : IsCDemandMax owner v c A κ Val S) (hVal : vStar owner v B c A ≤ Val) :
    v S - κ * totalCost owner c S ≥ vStar owner v B c A - κ * B ∧
    ((totalCost owner c S ≤ B ∧ vStar owner v B c A - κ * B ≤ v S) ∨
      (B < totalCost owner c S ∧ vStar owner v B c A < v S)) := by
  classical
  obtain ⟨hSA, hSv, hSmax⟩ := hS
  have tc_nonneg : ∀ T, 0 ≤ totalCost owner c T := fun T => by
    unfold totalCost
    refine Finset.sum_nonneg fun i _ => ?_
    have h := (hc i).2.2 ∅ (T ∩ G owner i) (Finset.empty_subset _)
    rw [(hc i).2.1] at h; exact h
  have tc_empty : totalCost owner c ∅ = 0 := by
    unfold totalCost
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.empty_inter]; exact (hc i).2.1
  have hne : (A.powerset.filter (fun T => totalCost owner c T ≤ B)).Nonempty :=
    ⟨∅, by simp [tc_empty, hB]⟩
  have hmax : ∃ O ∈ A.powerset.filter (fun T => totalCost owner c T ≤ B),
      v O = fmax (A.powerset.filter (fun T => totalCost owner c T ≤ B)) v := by
    unfold fmax; rw [dif_pos hne]
    obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup' hne v
    exact ⟨a, ha, h.symm⟩
  obtain ⟨O, hO, hOv⟩ := hmax
  rw [Finset.mem_filter, Finset.mem_powerset] at hO
  have hvs : vStar owner v B c A = v O := by unfold vStar; exact hOv.symm
  have h1 := hSmax O hO.1 (by rw [← hvs]; exact hVal)
  have hO2 := hO.2
  have h2 := tc_nonneg S
  rw [hvs]
  have key : v S - κ * totalCost owner c S ≥ v O - κ * B := by nlinarith
  refine ⟨key, ?_⟩
  by_cases hf : totalCost owner c S ≤ B
  · exact Or.inl ⟨hf, by nlinarith⟩
  · push Not at hf
    refine Or.inr ⟨hf, ?_⟩
    have : κ * B < κ * totalCost owner c S := mul_lt_mul_of_pos_left hf hκ
    linarith
