-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.isRegular_bCris
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:23:56.386705+00:00
-- url     : https://prove2.me/submissions/84a5d302-a34d-4d32-b5e6-85d4d4d6fadb

import Mathlib
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
import Definitions.hex_92.hex_3d.Def_GroundTheory_PAdicHodge_BCrisEigenMaps
import Definitions.hex_fd.hex_c5.Def_GroundTheory_PAdicHodge_BCrisEigen
import Theorems.hex_2b.hex_ef.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_forall_galB_eq_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_b7.hex_62.Thm_GroundTheory_PAdicHodge_ACris_image_fixedPoints_fractionRing
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_35.hex_ca.Thm_GroundTheory_PAdicHodge_ACris_smulCommClass_galBAction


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
open GroundTheory.LocalField EigenWitt EigenChar
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {L : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (hST : SenTateCharacters p) {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    [FiniteDimensional ℚ_[p] K] :
    letI := isDomain_bCris hε hζ
    letI := galBAction (K := K) hε
    haveI := smulCommClass_galBAction (K := K) hε
    IsRegular Gal(PadicAlgCl p/K) ℚ_[p] (BCris hε) :=
  letI := isDomain_bCris hε hζ
  letI := galBAction (K := K) hε
  haveI := smulCommClass_galBAction (K := K) hε
  { image_fixedPoints := image_fixedPoints_fractionRing (K := K) hε hζ
    isUnit_of_mem_span := fun b hb0 hb => isUnit_of_forall_galB_eq_mul hε hζ hST hb0 fun σ => by
      obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 (hb σ)
      exact ⟨q, (hq.symm.trans (Algebra.smul_def q b) :)⟩ }
end GroundTheory.PAdicHodge.ACris
