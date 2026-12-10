-- Prove2me | solution 1 for GuhaEPnI.MinOutput.thermal_exists
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T11:21:59.472584+00:00
-- url     : https://prove2.me/submissions/66530521-778d-43ac-9e46-0c1e92ef04c6

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_5c.hex_9e.Def_EntropyPhotonNumber
import Definitions.hex_20.hex_84.Def_GuhaEPnI_MinOutput_States
import Definitions.hex_e7.hex_b6.Def_OAI_Analysis_QuantumTrace_Basic
import Definitions.hex_44.hex_8d.Def_OAI_InformationTheory_PhotonNumber_SpectralLog

open OAI.EntropyPhotonNumber
open scoped ComplexConjugate

-- thermalWeight formula = IsThermal weight for r>0
theorem thermalWeight_eq_aux {n : ℕ} {r : ℝ} (hr : 0 < r) (k : NumberIndex n) :
    OAI.QuantumTrace.thermalWeight n r k = ∏ j, r ^ (k j) / (r + 1) ^ (k j + 1) := by
  unfold OAI.QuantumTrace.thermalWeight
  apply Finset.prod_congr rfl
  intro j _
  have h1 : r + 1 ≠ 0 := by linarith
  have h2 : (r + 1 : ℝ) ^ (k j + 1) ≠ 0 := pow_ne_zero _ h1
  rw [eq_div_iff h2, pow_succ, div_pow]
  field_simp

-- entries of diagonalState
theorem diagonalState_entry_aux {n : ℕ} (p : NumberIndex n → ℝ) (hp : ∀ k, 0 ≤ p k) (hs : HasSum p 1) (k l : NumberIndex n) :
    entry (diagonalState p hp hs).op k l = if k = l then (p k : ℂ) else 0 := by
  rw [entry, ← numberBasis_apply n k, ← numberBasis_apply n l, diagonalState_eigen, inner_smul_right,
    orthonormal_iff_ite.mp (numberBasis n).orthonormal k l]
  by_cases h : k = l
  · simp [h, eq_comm]
  · simp [h, Ne.symm h]

theorem solution (n : ℕ) :
    ∀ N : ℝ, 0 ≤ N → ∃ ρ : State n, GuhaEPnI.MinOutput.IsThermal N ρ := by
  intro N hN
  by_cases hN0 : N = 0
  · subst hN0
    -- p = delta_0
    let p : NumberIndex n → ℝ := fun k => if k = 0 then 1 else 0
    have hp : ∀ k, 0 ≤ p k := by intro k; simp [p]; split <;> norm_num
    have hs : HasSum p 1 := by
      have : (0 : NumberIndex n) = 0 := rfl
      simpa [p] using hasSum_ite_eq (0 : NumberIndex n) 1
    refine ⟨diagonalState p hp hs, ?_⟩
    intro k l
    rw [diagonalState_entry_aux]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true]
      have hprod : (∏ j, (0:ℝ) ^ (k j) / ((0:ℝ) + 1) ^ (k j + 1)) = p k := by
        simp [p]
        by_cases hk : k = 0
        · subst hk; simp
        · obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
            by_contra hc
            push_neg at hc
            apply hk
            funext j
            exact hc j
          have hz : (0:ℝ) ^ (k j) = 0 := by simp [hj]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
          simp [hk]
      rw [hprod]
    · simp [hkl]
  · have hr : 0 < N := lt_of_le_of_ne hN (Ne.symm hN0)
    refine ⟨thermalState n N hr, ?_⟩
    intro k l
    have hdiag := diagonalState_entry_aux (OAI.QuantumTrace.thermalWeight n N)
        (fun k => (OAI.QuantumTrace.thermalWeight_pos n hr k).le)
        (OAI.QuantumTrace.hasSum_thermalWeight n hr) k l
    -- thermalState unfolds to diagonalState
    show entry (thermalState n N hr).op k l = _
    unfold thermalState
    rw [hdiag]
    by_cases hkl : k = l
    · subst hkl; simp [thermalWeight_eq_aux hr]
    · simp [hkl]
