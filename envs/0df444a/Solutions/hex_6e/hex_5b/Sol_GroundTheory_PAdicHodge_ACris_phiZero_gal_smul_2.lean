-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.phiZero_gal_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:54:03.858318+00:00
-- url     : https://prove2.me/submissions/1624d997-1940-44bd-a9b5-27d03b5b4698

import Mathlib
import Definitions.hex_9f.hex_e1.Def_GroundTheory_PAdicHodge_FactorizationFactorialLe
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_eb.hex_95.Def_GroundTheory_PAdicHodge_ACrisGalois
import Theorems.hex_db.hex_04.Thm_GroundTheory_PAdicHodge_ACris_coe_gal_smul_zero
import Theorems.hex_06.hex_98.Thm_GroundTheory_PAdicHodge_ACris_phiAway_galAway
import Theorems.hex_ee.hex_73.Thm_GroundTheory_PAdicHodge_ACris_coe_phiZero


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
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "θ" => WittVector.fontaineTheta (normInteger ℂ_[p]) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger ℂ_[p]) p)
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (σ : Gal(PadicAlgCl p/K)) (y : ACrisZero ℂ_[p] p) :
    phiZero ℂ_[p] p (σ • y) = σ • phiZero ℂ_[p] p y :=
  Subtype.ext (by
    rw [coe_phiZero, coe_gal_smul_zero, coe_gal_smul_zero, coe_phiZero, phiAway_galAway])
end GroundTheory.PAdicHodge.ACris
