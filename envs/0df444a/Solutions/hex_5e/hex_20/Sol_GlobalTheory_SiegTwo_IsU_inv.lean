-- Prove2me | solution 1 for GlobalTheory.SiegTwo.IsU.inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:56:43.25405+00:00
-- url     : https://prove2.me/submissions/ea09bc6e-d48e-416a-a2e2-4adf02faae25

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
import Theorems.hex_96.hex_e2.Thm_GlobalTheory_SiegTwo_dm_mem
import Theorems.hex_0b.hex_73.Thm_GlobalTheory_SiegTwo_dc_mul
import Theorems.hex_b8.hex_e2.Thm_GlobalTheory_SiegTwo_dc_one
import Theorems.hex_23.hex_13.Thm_GlobalTheory_SiegTwo_one_mem_jets
import Theorems.hex_ac.hex_09.Thm_GlobalTheory_SiegQ_Good_inv
import Theorems.hex_51.hex_57.Thm_GlobalTheory_SiegQ_tc_congr
import Theorems.hex_92.hex_cb.Thm_GlobalTheory_SiegQ_tc_zero
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_Sieg_DlogOne_LD_inv
import Theorems.hex_d0.hex_5e.Thm_GlobalTheory_Sieg_Gal_Rel_inv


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
namespace IsU
theorem _root_.solution (hv : v ≠ 0) {U L : ℂ → ℂ} (h : IsU M A v U L) : IsU M A v (fun z => (U z)⁻¹) (fun z => -L z) := by
  have hd : Hol fun z => (U z)⁻¹ := h.dU.inv fun z hz => h.ne z (by simpa using hz)
  refine ⟨hd, h.dL.neg, fun z hz => inv_ne_zero (h.ne z hz), by simp [h.U0], by simp [h.L0], fun n => ?_⟩
  have hc : ∀ n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, dm (dc U L p.1) (dc (fun z => (U z)⁻¹) (fun z => -L z) p.2) =
      if n = 0 then (1, 0) else 0 := fun n => by
    rw [← dc_mul h.dU h.dL hd h.dL.fun_neg, ← dc_one]
    simp only [dc]
    rw [tc_congr (G := fun _ => 1) fun z hz => mul_inv_cancel₀ (h.ne z hz)]
    simp
  have h0 : ∀ x, dm (dc U L 0) x = x := fun x => by simp [dm, dc, tc_zero, h.U0, h.L0]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · have := hc 0
      simp only [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, h0, if_true] at this
      rw [this]; exact one_mem_jets
    · have h1 := hc (n + 1)
      simp only [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map, h0, Nat.succ_ne_zero, if_false] at h1
      rw [eq_neg_of_add_eq_zero_left h1]
      refine neg_mem (sum_mem fun p hp => ?_)
      have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have := dm_mem hv (h.mem (p.1 + 1)) (ih p.2 (by omega))
      rw [← Nat.cast_add, show p.1 + 1 + p.2 = n + 1 by omega] at this
      exact this
end IsU
end GlobalTheory.SiegTwo
