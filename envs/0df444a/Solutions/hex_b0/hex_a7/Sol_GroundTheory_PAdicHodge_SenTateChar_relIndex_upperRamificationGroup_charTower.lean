-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.relIndex_upperRamificationGroup_charTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:05:23.452885+00:00
-- url     : https://prove2.me/submissions/78023e9b-0309-40bd-af5f-53f0c8388ec2

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_f2.hex_cd.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_spec
import Theorems.hex_c4.hex_e1.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_mono
import Theorems.hex_b3.hex_0a.Thm_GroundTheory_PAdicHodge_SenTateChar_upperRamificationGroup_charTower_eq_map
import Theorems.hex_50.hex_e5.Thm_GroundTheory_PAdicHodge_SenTateChar_relIndex_charTowerGal
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_2b.hex_68.Thm_GroundTheory_PAdicHodge_SenTateChar_charTowerGal_antitone
import Theorems.hex_c1.hex_e0.Thm_GroundTheory_PAdicHodge_SenTateChar_fixingSubgroup_charTower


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
theorem _root_.solution (hη : Continuous η)
    (hA : ∀ n, artinImage K η n ≠ ⊥) {k n' j : ℕ} (hn'j : n' ≤ j) (h2 : 2 ≤ artinLevel K η n')
    (hjk : artinLevel K η j ≤ k)
    [FiniteDimensional K (charTower η k)] [IsAbelianGalois K (charTower η k)] :
    (upperRamificationGroup K (charTower η k) j).relIndex
        (upperRamificationGroup K (charTower η k) n') =
      p ^ (artinLevel K η j - artinLevel K η n') := by
  have hmono := artinLevel_mono hA hn'j
  have h2j : 2 ≤ artinLevel K η j := h2.trans hmono
  rw [upperRamificationGroup_charTower_eq_map hη (hA j) h2j,
    upperRamificationGroup_charTower_eq_map hη (hA n') h2, Subgroup.relIndex_map_map,
    (charTower η k).restrictNormalHom_ker, fixingSubgroup_charTower hη, min_eq_left hjk,
    min_eq_left (hmono.trans hjk), sup_eq_left.2 (charTowerGal_antitone η hjk),
    sup_eq_left.2 (charTowerGal_antitone η (hmono.trans hjk))]
  obtain ⟨hle, a, ha, ha'⟩ := artinLevel_spec (hA n')
  exact relIndex_charTowerGal h2 hmono (Subgroup.map_le_range η _ ha) (hle ha) ha'
end GroundTheory.PAdicHodge.SenTateChar
