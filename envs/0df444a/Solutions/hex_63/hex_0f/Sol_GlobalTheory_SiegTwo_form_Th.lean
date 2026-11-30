-- Prove2me | solution 1 for GlobalTheory.SiegTwo.form_Th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:57:50.810266+00:00
-- url     : https://prove2.me/submissions/0e358748-8bc0-49ed-bfa1-15c789b957f2

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableAtGP
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitQExpansionCoeffsIntegral
import Definitions.hex_db.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitQExpansionCoefficients
import Definitions.hex_30.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplex
import Definitions.hex_43.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisActionSiegelUnitInTower
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinsupp
import Theorems.hex_4b.hex_67.Thm_GlobalTheory_SiegTwo_IsU_mul
import Theorems.hex_a4.hex_d0.Thm_GlobalTheory_SiegTwo_Form_congr
import Theorems.hex_72.hex_17.Thm_GlobalTheory_SiegTwo_Form_mono
import Theorems.hex_02.hex_07.Thm_GlobalTheory_SiegTwo_Form_mul
import Theorems.hex_5a.hex_47.Thm_GlobalTheory_SiegTwo_form_base
import Theorems.hex_07.hex_55.Thm_GlobalTheory_SiegTwo_form_step
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_44.hex_fd.Thm_GlobalTheory_Sieg_DlogOne_LD_zpow_neg
import Theorems.hex_17.hex_f3.Thm_GlobalTheory_Sieg_Gal_Cj_congr
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
import Theorems.hex_00.hex_fe.Thm_GlobalTheory_Sieg_Gal_Rel_congr
import Theorems.hex_46.hex_06.Thm_GlobalTheory_Sieg_Gal_Rel_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open GlobalTheory.Sieg GlobalTheory.QFam GlobalTheory.SiegQ GlobalTheory.Sieg.DlogOne GlobalTheory.Sieg.Model Filter
open GlobalTheory GlobalTheory.SiegTwo
variable {M : ℕ} {A : ℤ} {v : ℂ}
namespace GlobalTheory.SiegTwo
theorem _root_.solution (hM : 0 < M) (hv : ‖v‖ = 1) {j B : ℤ} (h0 : ¬ (M : ℤ) ∣ B) (hd : (M : ℤ) ∣ B - A * j) :
    Form M A v (fun z => Th (z ^ M) (z ^ B * v ^ j)) (fun z => j * E (z ^ M) (z ^ B * v ^ j)) := by
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  have hMz : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨B0, n, rfl, b1, b2⟩ : ∃ (B0 : ℕ) (n : ℤ), B = B0 + n * M ∧ 0 < B0 ∧ B0 < M := by
    have a1 := Int.emod_nonneg B hMz.ne'
    have a2 := Int.emod_lt_of_pos B hMz
    have a3 : B % M ≠ 0 := fun h => h0 (Int.dvd_of_emod_eq_zero h)
    refine ⟨(B % M).toNat, B / M, ?_, by omega, by omega⟩
    rw [Int.toNat_of_nonneg a1, mul_comm, Int.emod_add_mul_ediv]
  have hd0 : (M : ℤ) ∣ B0 - A * j := by
    have := dvd_sub hd (dvd_mul_left (M : ℤ) n)
    rwa [show B0 + n * (M : ℤ) - A * j - n * M = B0 - A * j by ring] at this
  have hne : ∀ n : ℤ, (B0 : ℤ) + n * M ≠ 0 := fun m h => by
    have : (M : ℤ) ∣ B0 := ⟨-m, by linarith⟩
    have := Int.le_of_dvd (by exact_mod_cast b1) this
    omega
  have hdn : ∀ n : ℤ, (M : ℤ) ∣ B0 + n * M - A * j := fun m => by
    have := dvd_add hd0 (dvd_mul_left (M : ℤ) m)
    rwa [show B0 - A * j + m * (M : ℤ) = B0 + m * M - A * j by ring] at this
  clear h0 hd
  induction n using Int.induction_on with
  | zero => simpa using form_base hM hv b1 b2 hd0
  | succ n ih =>
    refine ((Form.mono (σ := -1) (k := -(B0 + n * M)) (i := -j) (Or.inr rfl) ?_).mul hv0 ih).congr fun z a b => ?_
    · have := (hdn n).neg_right
      rwa [show -(B0 + n * (M : ℤ) - A * j) = -(B0 + n * M) - A * -j by ring] at this
    · have := form_step hM hv (j := j) (hne n) a b
      rw [show (B0 : ℤ) + (n + 1) * M = B0 + n * M + M by ring, this.1, this.2]
      push_cast
      exact ⟨rfl, by ring⟩
  | pred n ih =>
    refine ((Form.mono (σ := -1) (k := B0 + (-n - 1) * M) (i := j) (Or.inr rfl) (hdn _)).mul hv0 ih).congr
      fun z a b => ?_
    have := form_step hM hv (j := j) (hne (-n - 1)) a b
    rw [show (B0 : ℤ) + (-n - 1) * M + M = B0 + -n * M by ring] at this
    rw [this.1, this.2, zpow_neg, zpow_neg]
    have := zpow_ne_zero (B0 + (-n - 1) * (M : ℤ)) a
    have := zpow_ne_zero j hv0
    exact ⟨by field_simp, by ring⟩
end GlobalTheory.SiegTwo
