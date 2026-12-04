-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.algebraMap_padicInt_bCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:35:46.451698+00:00
-- url     : https://prove2.me/submissions/389371c3-9362-4250-91ce-88306961cdf3

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0a.hex_3c.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_0d.hex_91.Thm_GroundTheory_PAdicHodge_ACris_iotaPlus_algebraMap
import Theorems.hex_40.hex_81.Thm_GroundTheory_PAdicHodge_ACris_iota_padicInt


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
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) (a : ℤ_[p]) :
    algebraMap (BCrisPlus ℂ_[p] p) (BCris hε) (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p)
      (algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p) (IsPerfectoidField.padicIntToWitt p a))) =
      algebraMap ℚ_[p] (BCris hε) (a : ℚ_[p]) :=
  iotaB_injective hε hζ (((iotaB_algebraMap hε hζ _).trans (congrArg (algebraMap 𝔹 𝔹dR)
    ((iotaPlus_algebraMap _).trans (iota_padicInt a)))).trans
    ((iotaB_algebraMap_padic hε hζ _).trans (IsScalarTower.algebraMap_apply ℚ_[p] 𝔹 𝔹dR _)).symm)
end GroundTheory.PAdicHodge.ACris
