-- Prove2me | solution 1 for GroundTheory.PAdicHodge.bDeRham_exists_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:46.239663+00:00
-- url     : https://prove2.me/submissions/34fa065b-4c0d-440e-acc3-a206878616f5

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_15.hex_86.Thm_GroundTheory_PAdicHodge_bDeRham_exists_mem_fil
import Theorems.hex_bc.hex_dc.Thm_GroundTheory_PAdicHodge_bDeRham_exists_not_mem_fil
import Theorems.hex_c7.hex_4a.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_fil_antitone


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
open IsLocalRing TensorProduct Module
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
local notation "Fil" => IsPerfectoidField.fil ℂ_[p] p
namespace GroundTheory.PAdicHodge
theorem _root_.solution {x : 𝔹dR} (hx : x ≠ 0) : ∃ i : ℤ, x ∈ Fil i ∧ x ∉ Fil (i + 1) := by
  obtain ⟨j, hj⟩ := bDeRham_exists_not_mem_fil hx
  have hbdd : ∃ b : ℤ, ∀ z : ℤ, x ∈ Fil z → z ≤ b := by
    refine ⟨j, fun z hz => ?_⟩
    by_contra hlt
    push Not at hlt
    exact hj (IsPerfectoidField.fil_antitone ℂ_[p] p hlt.le hz)
  obtain ⟨i, hi, hmax⟩ := Int.exists_greatest_of_bdd hbdd (bDeRham_exists_mem_fil x)
  exact ⟨i, hi, fun h => by have := hmax _ h; omega⟩
end GroundTheory.PAdicHodge
