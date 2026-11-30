-- Prove2me | solution 1 for GroundTheory.PAdicHodge.filDdR_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:29.062445+00:00
-- url     : https://prove2.me/submissions/1a454691-03c6-46cd-b3ef-11539bfb173c

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
import Theorems.hex_d9.hex_cb.Thm_GroundTheory_PAdicHodge_filTensor_antitone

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
variable (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (V : Type*) [AddCommGroup V]
  [Module ℚ_[p] V]
variable {K V}
variable [FiniteDimensional ℚ_[p] V]
variable (ρ : Representation ℚ_[p] Gal(PadicAlgCl p/K) V)
omit [FiniteDimensional ℚ_[p] V]
variable (K)
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Antitone (filDdR K ρ) := fun _ _ hij =>
  inf_le_inf_left _ (filTensor_antitone K V hij)
end GroundTheory.PAdicHodge
