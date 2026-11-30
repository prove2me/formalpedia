-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SymA.uh_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:42:23.918308+00:00
-- url     : https://prove2.me/submissions/2bbee284-c5d9-4619-8002-63045b613e7f

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_fa.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_MulVecApplyOfRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SymA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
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

theorem hpk_ct_aux (k r : ℕ) : (Hpk k r)ᴴ = Hpk k r := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  unfold Hpk
  simp only [Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | norm_num

theorem solution {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
    (hg : g ∈ UH (Hpk k r)) : g⁻¹ ∈ UH (Hpk k r) := by
  have hg' : gᴴ * Hpk k r * g = Hpk k r := hg
  have hinv := uh_inv_eq_aux hg'
  have hR := uh_right_aux hg'
  have hH := hpk_sq_aux k r
  have hct := hpk_ct_aux k r
  have h2 : g * Hpk k r * gᴴ = Hpk k r := by
    calc g * Hpk k r * gᴴ = g * (Hpk k r * gᴴ * Hpk k r) * Hpk k r := by
          simp only [Matrix.mul_assoc, hH, Matrix.mul_one]
      _ = Hpk k r := by rw [hR, Matrix.one_mul]
  show (g⁻¹)ᴴ * Hpk k r * g⁻¹ = Hpk k r
  rw [hinv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hct, Matrix.conjTranspose_conjTranspose]
  calc Hpk k r * (g * Hpk k r) * Hpk k r * (Hpk k r * gᴴ * Hpk k r)
      = Hpk k r * (g * (Hpk k r * Hpk k r) * Hpk k r * gᴴ) * Hpk k r := by simp only [Matrix.mul_assoc]
    _ = Hpk k r * (g * Hpk k r * gᴴ) * Hpk k r := by rw [hH, Matrix.mul_one]
    _ = Hpk k r := by rw [h2, hH, Matrix.one_mul]

