-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.relIndex_charTowerGal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:36:28.132461+00:00
-- url     : https://prove2.me/submissions/deb92b96-3410-4228-89e5-8e42a15bf582

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_e1.hex_47.Thm_GroundTheory_PAdicHodge_SenTateChar_relIndex_unitsOneAdd_inf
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
omit [FiniteDimensional ℚ_[p] K]
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) {a : ℤ_[p]ˣ} (haR : a ∈ η.range)
    (ha : a ∈ unitsOneAdd p s) (ha' : a ∉ unitsOneAdd p (s + 1)) :
    (charTowerGal η t).relIndex (charTowerGal η s) = p ^ (t - s) := by
  rw [charTowerGal, charTowerGal, Subgroup.relIndex_comap, Subgroup.map_comap_eq,
    ← Subgroup.inf_relIndex_right, inf_comm η.range, ← inf_assoc,
    inf_eq_left.2 (unitsOneAdd_antitone hst)]
  have h := relIndex_unitsOneAdd_inf hs η.range haR ha ha' (t - s)
  rwa [Nat.add_sub_cancel' hst] at h
end GroundTheory.PAdicHodge.SenTateChar
