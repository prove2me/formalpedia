-- Prove2me | solution 2 for GroundTheory.PAdicHodge.SenTateChar.map_mem_charTower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:20:41.790333+00:00
-- url     : https://prove2.me/submissions/8a622125-0e03-4719-990d-d6c026680e03

import Mathlib
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_72.hex_f2.Def_GroundTheory_PAdicHodge_FieldOfNormsCyclBase
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_40.hex_4b.Def_GroundTheory_PAdicHodge_SenTateCharUnits
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Theorems.hex_c9.hex_ad.Thm_GroundTheory_PAdicHodge_SenTateChar_isGalois_charTower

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
theorem _root_.solution (hη : Continuous η) {k : ℕ} (σ : Gal(PadicAlgCl p/K)) {y : PadicAlgCl p}
    (hy : y ∈ charTower η k) : σ y ∈ charTower η k := by
  have := isGalois_charTower hη k
  have h : σ y = ((σ.restrictNormal (charTower η k) ⟨y, hy⟩ : charTower η k) : PadicAlgCl p) :=
    (AlgEquiv.restrictNormal_commutes σ (charTower η k) ⟨y, hy⟩).symm
  rw [h]
  exact SetLike.coe_mem _
end GroundTheory.PAdicHodge.SenTateChar
