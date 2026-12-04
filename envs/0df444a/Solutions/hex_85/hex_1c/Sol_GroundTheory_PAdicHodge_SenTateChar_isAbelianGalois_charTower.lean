-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.isAbelianGalois_charTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:34.698687+00:00
-- url     : https://prove2.me/submissions/8cab7bf5-fcac-4bf9-8163-2306949886ef

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Theorems.hex_c9.hex_ad.Thm_GroundTheory_PAdicHodge_SenTateChar_isGalois_charTower
import Theorems.hex_dd.hex_9d.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_charTower_eq_one_iff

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
variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
variable {K} (η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ)
variable {η}
variable (η)
variable {η}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) (k : ℕ) : IsAbelianGalois K (charTower η k) := by
  have := isGalois_charTower hη k
  refine { toIsGalois := inferInstance, toIsMulCommutative := ⟨⟨fun a b => ?_⟩⟩ }
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := charTower η k)
    (E := PadicAlgCl p) a
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := charTower η k)
    (E := PadicAlgCl p) b
  rw [← map_mul, ← map_mul, ← div_eq_one, ← map_div]
  rw [restrictNormalHom_charTower_eq_one_iff hη, map_div, map_mul, map_mul, mul_comm (η σ), div_self']
  exact one_mem _
end GroundTheory.PAdicHodge.SenTateChar
