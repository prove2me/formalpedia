-- Prove2me | solution 1 for GroundTheory.PAdicHodge.grMap_zero_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:41.95539+00:00
-- url     : https://prove2.me/submissions/e2aaed3a-af2b-454c-ba97-2f313a649d97

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_d1.hex_7d.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_grMap_mk
import Theorems.hex_ea.hex_86.Thm_GroundTheory_PAdicHodge_maximalIdeal_eq_span_tBdR
import Theorems.hex_19.hex_66.Thm_GroundTheory_PAdicHodge_thetaAlgHom_apply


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
theorem _root_.solution (b : 𝔹) (h : algebraMap 𝔹 𝔹dR b ∈ Fil 0) :
    IsPerfectoidField.grMap maximalIdeal_eq_span_tBdR 0 ⟨algebraMap 𝔹 𝔹dR b, h⟩ =
      thetaAlgHom p b := by
  have e : algebraMap 𝔹 𝔹dR b = algebraMap 𝔹 𝔹dR (tBdR p) ^ (0 : ℤ) * algebraMap 𝔹 𝔹dR b := by
    rw [zpow_zero, one_mul]
  have h' : algebraMap 𝔹 𝔹dR (tBdR p) ^ (0 : ℤ) * algebraMap 𝔹 𝔹dR b ∈ Fil 0 := by
    rw [← e]
    exact h
  have : (⟨algebraMap 𝔹 𝔹dR b, h⟩ : Fil 0) = ⟨_, h'⟩ := Subtype.ext e
  rw [this, IsPerfectoidField.grMap_mk, thetaAlgHom_apply]
end GroundTheory.PAdicHodge
