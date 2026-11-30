-- Prove2me | solution 1 for GroundTheory.PAdicHodge.one_add_gal_smul_qBdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:16:48.896562+00:00
-- url     : https://prove2.me/submissions/ff39fa66-9854-4824-be6d-f67acee05f94

import Mathlib
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_5c.hex_c6.Def_GroundTheory_PAdicHodge_BStPeriod
import Theorems.hex_e7.hex_2e.Thm_GroundTheory_PAdicHodge_one_add_qBdR
import Theorems.hex_4b.hex_94.Thm_GroundTheory_PAdicHodge_AInf_gal_smul_teichmuller
import Theorems.hex_dd.hex_8b.Thm_GroundTheory_PAdicHodge_gal_smul_bdR_def
import Theorems.hex_e4.hex_96.Thm_GroundTheory_PAdicHodge_gal_smul_wittToBDeRhamPlus
import Theorems.hex_b1.hex_28.Thm_GroundTheory_PAdicHodge_muBdR_eq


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
open Ideal WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔪" => maximalIdeal (BDeRhamPlus (normInteger ℂ_[p]) p)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) :
    1 + σ • qBdR (p := p) = (1 + qBdR) * (1 + muBdR p (kummerEta σ)) := by
  have h1 : σ • (1 + qBdR (p := p)) = 1 + σ • qBdR := by rw [smul_add, smul_one]
  rw [← h1, one_add_qBdR, muBdR_eq, add_sub_cancel, smul_mul', gal_smul_wittToBDeRhamPlus,
    AInf.gal_smul_teichmuller, pFlat_mul_kummerEta, map_mul, map_mul, gal_smul_bdR_def (x := algebraMap _ _ _),
    RingHom.map_rat_algebraMap, mul_assoc]
end GroundTheory.PAdicHodge
