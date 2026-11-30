-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS.UH_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:41:23.46613+00:00
-- url     : https://prove2.me/submissions/8f355ffa-145e-45b0-ba1a-d5425fc4ce33

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_57.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntSOfSIntFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.IntS
open Formalism.QuantumDeterminants
variable (k r : ℕ)
variable {k r}
theorem hpk_sq_aux (k r : ℕ) : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  set c : ℕ := if i.val < r ∨ r + k < i.val then 2 * r + k - i.val else i.val with hc
  have hcl : c < 2 * r + k + 1 := by rw [hc]; split_ifs <;> omega
  have key : ∀ l : Fin (2 * r + k + 1), Hpk k r i l * Hpk k r l j =
      if l.val = c then (if i = j then 1 else 0) else 0 := by
    intro l
    unfold Hpk
    rw [hc]
    simp only [Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | norm_num
  simp_rw [key]
  rw [Finset.sum_eq_single ⟨c, hcl⟩]
  · simp
  · intro l _ hl
    have : l.val ≠ c := fun h => hl (Fin.ext h)
    simp [this]
  · simp

theorem uh_left_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : Hpk k r * gᴴ * Hpk k r * g = 1 := by
  calc Hpk k r * gᴴ * Hpk k r * g = Hpk k r * (gᴴ * Hpk k r * g) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hg, hpk_sq_aux]

theorem uh_inv_eq_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : g⁻¹ = Hpk k r * gᴴ * Hpk k r :=
  Matrix.inv_eq_left_inv (uh_left_aux hg)

theorem uh_right_aux {k r : ℕ} {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : gᴴ * Hpk k r * g = Hpk k r) : g * (Hpk k r * gᴴ * Hpk k r) = 1 :=
  mul_eq_one_comm.mp (uh_left_aux hg)

theorem solution {g : Mat k r} (hg : g ∈ UH (Hpk k r)) : g * g⁻¹ = 1 := by
  rw [uh_inv_eq_aux hg]
  exact uh_right_aux hg

