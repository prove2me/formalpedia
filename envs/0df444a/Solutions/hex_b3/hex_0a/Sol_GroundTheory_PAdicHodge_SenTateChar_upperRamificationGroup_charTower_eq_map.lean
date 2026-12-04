-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.upperRamificationGroup_charTower_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T17:25:12.398496+00:00
-- url     : https://prove2.me/submissions/9a5a3c14-4284-4250-93cc-594a33b97290

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_7e.hex_fc.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_mem_upperRamificationGroup_iff_level
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_dd.hex_9d.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_charTower_eq_one_iff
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
theorem _root_.solution (hη : Continuous η) {k n : ℕ}
    (hA : artinImage K η n ≠ ⊥) (h2 : 2 ≤ artinLevel K η n)
    [FiniteDimensional K (charTower η k)] [IsAbelianGalois K (charTower η k)] :
    upperRamificationGroup K (charTower η k) n =
      (charTowerGal η (min (artinLevel K η n) k)).map
        (AlgEquiv.restrictNormalHom (charTower η k)) := by
  ext g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := charTower η k)
    (E := PadicAlgCl p) g
  rw [restrictNormalHom_mem_upperRamificationGroup_iff_level hη hA h2]
  constructor
  · intro h
    exact ⟨σ, h, rfl⟩
  · rintro ⟨σ', hσ', heq⟩
    have h1 : AlgEquiv.restrictNormalHom (charTower η k) (σ'⁻¹ * σ) = 1 := by
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    have h2' := (restrictNormalHom_charTower_eq_one_iff hη k _).1 h1
    have e : η σ = η σ' * η (σ'⁻¹ * σ) := by rw [map_mul, map_inv, mul_inv_cancel_left]
    rw [e]
    exact mul_mem hσ' (unitsOneAdd_antitone (min_le_right _ _) h2')
end GroundTheory.PAdicHodge.SenTateChar
