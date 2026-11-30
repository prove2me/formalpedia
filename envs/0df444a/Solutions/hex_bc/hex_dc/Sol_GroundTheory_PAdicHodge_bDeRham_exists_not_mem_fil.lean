-- Prove2me | solution 1 for GroundTheory.PAdicHodge.bDeRham_exists_not_mem_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:41.038589+00:00
-- url     : https://prove2.me/submissions/842ae179-2723-4b01-8dbe-dede9454a02c

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_10.hex_34.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_iInf_fil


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
theorem _root_.solution {x : 𝔹dR} (hx : x ≠ 0) : ∃ i : ℤ, x ∉ Fil i := by
  by_contra h
  push Not at h
  apply hx
  have : x ∈ ⨅ i, Fil i := (Submodule.mem_iInf _).2 h
  rwa [IsPerfectoidField.iInf_fil, Submodule.mem_bot] at this
end GroundTheory.PAdicHodge
