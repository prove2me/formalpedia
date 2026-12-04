-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.artinImage_sup_unitsOneAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:46:16.668253+00:00
-- url     : https://prove2.me/submissions/6f593f5e-d145-46f3-9f60-7fae5cc2f68e

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_f2.hex_cd.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_spec
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_d8.hex_e5.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_mul_inv_pow_mem
import Theorems.hex_79.hex_14.Thm_GroundTheory_PAdicHodge_SenTateChar_unitsOneAdd_antitone


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution {n : ℕ} (hA : artinImage K η n ≠ ⊥) (h2 : 2 ≤ artinLevel K η n)
    (k : ℕ) : artinImage K η n ⊔ unitsOneAdd p k = unitsOneAdd p (min (artinLevel K η n) k) := by
  obtain ⟨hle, a, ha, ha'⟩ := artinLevel_spec hA
  apply le_antisymm
  · exact sup_le (hle.trans (unitsOneAdd_antitone (min_le_left _ _)))
      (unitsOneAdd_antitone (min_le_right _ _))
  · intro b hb
    rcases le_total k (artinLevel K η n) with hk | hk
    · rw [min_eq_right hk] at hb
      exact Subgroup.mem_sup_right hb
    · rw [min_eq_left hk] at hb
      obtain ⟨j, hj⟩ := exists_mul_inv_pow_mem h2 (hle ha) ha' hb k
      have e : b = a ^ j * (b * (a ^ j)⁻¹) := by rw [mul_comm, inv_mul_cancel_right]
      rw [e]
      exact Subgroup.mul_mem_sup (pow_mem ha j) hj
end GroundTheory.PAdicHodge.SenTateChar
