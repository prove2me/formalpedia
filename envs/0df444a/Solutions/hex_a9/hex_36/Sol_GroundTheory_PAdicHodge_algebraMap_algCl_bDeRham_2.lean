-- Prove2me | solution 2 for GroundTheory.PAdicHodge.algebraMap_algCl_bDeRham
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:40:08.973026+00:00
-- url     : https://prove2.me/submissions/d92ed64b-a2da-445b-9eb1-00ee1f900224

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_0c.hex_ef.Def_GroundTheory_PAdicHodge_AdmissibleField
import Definitions.hex_0f.hex_84.Def_GroundTheory_PAdicHodge_BdRInvariants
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
theorem solution (x : PadicAlgCl p) :
    algebraMap (PadicAlgCl p) 𝔹dR x = algebraMap 𝔹 𝔹dR (algClToBdR p x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
