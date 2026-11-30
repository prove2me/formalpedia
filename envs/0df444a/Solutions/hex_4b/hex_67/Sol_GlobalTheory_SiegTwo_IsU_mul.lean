-- Prove2me | solution 1 for GlobalTheory.SiegTwo.IsU.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:57:45.49805+00:00
-- url     : https://prove2.me/submissions/ff124969-f4e8-448a-83b7-d05b4e1f68dd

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
import Theorems.hex_98.hex_e3.Thm_GlobalTheory_Glue_IsNTr_add
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4c.hex_fc.Thm_GlobalTheory_QFam_HasQ_add
import Theorems.hex_b7.hex_36.Thm_GlobalTheory_Sieg_DlogOne_LD_mul
import Theorems.hex_bf.hex_9d.Thm_GlobalTheory_Sieg_Gal_Cj_mul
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
namespace IsU
theorem _root_.solution (hv : v ≠ 0) {U L U' L' : ℂ → ℂ} (h : IsU M A v U L) (h' : IsU M A v U' L') :
    IsU M A v (fun z => U z * U' z) (fun z => L z + L' z) :=
  ⟨h.dU.mul h'.dU, h.dL.add h'.dL, fun z hz => mul_ne_zero (h.ne z hz) (h'.ne z hz), by simp [h.U0, h'.U0],
    by simp [h.L0, h'.L0], fun n => by
    rw [dc_mul h.dU h.dL h'.dU h'.dL]
    refine sum_mem fun p hp => ?_
    have := dm_mem hv (h.mem p.1) (h'.mem p.2)
    rwa [← Nat.cast_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at this⟩
end IsU
end GlobalTheory.SiegTwo
