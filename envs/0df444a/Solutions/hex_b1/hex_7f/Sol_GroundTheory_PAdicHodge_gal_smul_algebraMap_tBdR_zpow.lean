-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_algebraMap_tBdR_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:57.34182+00:00
-- url     : https://prove2.me/submissions/e17a3a44-9b07-468e-8c69-06a1c5c4cd98

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Theorems.hex_b9.hex_ae.Thm_GroundTheory_PAdicHodge_gal_smul_tBdR_eq_unit_mul
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def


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
open Ideal IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) (i : ℤ) :
    σ • (algebraMap 𝔹 𝔹dR (tBdR p) ^ i) =
      algebraMap 𝔹 𝔹dR ((cycloUnitBdR σ ^ i : 𝔹ˣ) : 𝔹) * algebraMap 𝔹 𝔹dR (tBdR p) ^ i := by
  rw [gal_smul_bDeRham_def, map_zpow₀, galBdRField_algebraMap, gal_smul_tBdR_eq_unit_mul, map_mul,
    mul_zpow, IsPerfectoidField.algebraMap_units_zpow]
end GroundTheory.PAdicHodge
