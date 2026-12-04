-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.galB_periodTCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:58.378819+00:00
-- url     : https://prove2.me/submissions/93182348-7835-4095-b816-ca123696dc4d

import Mathlib
import Definitions.hex_5c.hex_44.Def_GroundTheory_PAdicHodge_ExistsNormLeOfNormLtOneFinite
import Definitions.hex_77.hex_e4.Def_GroundTheory_PAdicHodge_WAKummerBCris
import Theorems.hex_bf.hex_67.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_padicInt_bCris
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_3a.hex_a9.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap
import Theorems.hex_e8.hex_b3.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_algebraMap_plus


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
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) (σ : Gal(PadicAlgCl p/K)) :
    galB hε σ (periodTCris hε) =
      algebraMap ℚ_[p] (BCris hε) ((cycloChar K σ : ℤ_[p]) : ℚ_[p]) * periodTCris hε :=
  (galB_algebraMap hε σ _).trans ((congrArg (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε))
    ((gal_smul_algebraMap_plus σ _).trans (congrArg (algebraMap (ACris ℂ_[p] p) (BCrisPlus ℂ_[p] p))
      (gal_smul_periodT σ hε)))).trans ((congrArg (algebraMap (BCrisPlus ℂ_[p] p) (BCris hε))
      (map_mul _ _ _)).trans ((map_mul _ _ _).trans
        (congrArg (· * periodTCris hε) (algebraMap_padicInt_bCris hε hζ _)))))
end GroundTheory.PAdicHodge.ACris
