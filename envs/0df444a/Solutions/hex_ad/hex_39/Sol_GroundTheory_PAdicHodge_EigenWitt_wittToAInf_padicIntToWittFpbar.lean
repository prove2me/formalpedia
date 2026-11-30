-- Prove2me | solution 1 for GroundTheory.PAdicHodge.EigenWitt.wittToAInf_padicIntToWittFpbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:59:21.446344+00:00
-- url     : https://prove2.me/submissions/0a493561-dbea-4870-929d-b4dd6b190e0b

import Mathlib
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_0f.hex_44.Def_GroundTheory_PAdicHodge_TiltAlgClosed
import Definitions.hex_ff.hex_c9.Def_GroundTheory_PAdicHodge_TiltField
import Definitions.hex_87.hex_51.Def_GroundTheory_PAdicHodge_BdRAlg
import Definitions.hex_54.hex_fc.Def_GroundTheory_PAdicHodge_BCrisEigenWitt
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.EigenWitt
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "C♭" => Tilt ℂ_[p] NormedField.valuation (normInteger ℂ_[p]) normInteger_integers p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
namespace GroundTheory.PAdicHodge.EigenWitt
theorem _root_.solution (z : ℤ_[p]) :
    wittToAInf (padicIntToWittFpbar z) = IsPerfectoidField.padicIntToWitt p z := by
  ext n
  simp only [wittToAInf, padicIntToWittFpbar, IsPerfectoidField.padicIntToWitt, RingHom.comp_apply,
    WittVector.map_coeff]
  exact RingHom.congr_fun (RingHom.ext_zmod (fpbarToPreTilt.comp (ZMod.castHom (dvd_refl p) (Fpbar p)))
    (ZMod.castHom (dvd_refl p) 𝒪♭)) _
end GroundTheory.PAdicHodge.EigenWitt
