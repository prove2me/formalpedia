-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.image_fixedPoints_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:11:07.165903+00:00
-- url     : https://prove2.me/submissions/836234c2-4427-4fbf-975b-cefdb5d98e14

import Mathlib
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Theorems.hex_26.hex_f8.Thm_GroundTheory_PAdicHodge_image_fixedPoints_fractionRing_of_embedding
import Theorems.hex_98.hex_96.Thm_GroundTheory_PAdicHodge_ACris_exists_fixed_iotaB_eq
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_8c.hex_72.Thm_GroundTheory_PAdicHodge_ACris_iotaB_mem_fracBCris
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris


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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K] :
    letI := isDomain_bCris hε hζ
    letI := galBAction (K := K) hε
    letI := IsFractionRing.mulSemiringAction Gal(PadicAlgCl p/K) (BCris hε) (FractionRing (BCris hε))
    algebraMap (BCris hε) (FractionRing (BCris hε)) ''
        MulAction.fixedPoints Gal(PadicAlgCl p/K) (BCris hε) =
      MulAction.fixedPoints Gal(PadicAlgCl p/K) (FractionRing (BCris hε)) :=
  letI := isDomain_bCris hε hζ
  letI := galBAction (K := K) hε
  image_fixedPoints_fractionRing_of_embedding (iotaB hε hζ) (iotaB_injective hε hζ)
    (fun σ b => iotaB_galB (K := K) hε hζ σ b)
    (fun a b _ h => exists_fixed_iotaB_eq (K := K) hε hζ
      (div_mem (iotaB_mem_fracBCris hε hζ a) (iotaB_mem_fracBCris hε hζ b)) h)
end GroundTheory.PAdicHodge.ACris
