-- Prove2me | solution 1 for GroundTheory.PAdicHodge.gal_smul_sub_mem_fil_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:37:56.047606+00:00
-- url     : https://prove2.me/submissions/e00f3b78-30a7-444f-acf9-fae5f5a9474d

import Mathlib
import Definitions.hex_03.hex_eb.Def_GroundTheory_PAdicHodge_UntiltFrobeniusEquivSymmEpsilonNeOne
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_25.hex_28.Def_GroundTheory_PAdicHodge_BdRAlgCl
import Definitions.hex_d0.hex_98.Def_GroundTheory_PAdicHodge_ThetaBDeRhamPlusFieldCycloUnitBdRZpow
import Theorems.hex_e7.hex_ce.Thm_GroundTheory_PAdicHodge_gal_smul_mem_fil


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
theorem _root_.solution (σ : Gal(PadicAlgCl p/L)) {i : ℤ} {x y : 𝔹dR}
    (h : x - y ∈ IsPerfectoidField.fil ℂ_[p] p (i + 1)) :
    σ • x - σ • y ∈ IsPerfectoidField.fil ℂ_[p] p (i + 1) := by
  rw [← smul_sub]
  exact gal_smul_mem_fil σ h
end GroundTheory.PAdicHodge
