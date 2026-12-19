-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.isUnit_of_galB_eigen_of_finiteIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:26:40.36661+00:00
-- url     : https://prove2.me/submissions/ec67542c-de16-4df7-a150-277d334d2fa9

import Mathlib
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_34.hex_72.Def_GroundTheory_PAdicHodge_WAFracNorm
import Theorems.hex_7e.hex_2f.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_eigen_of_finiteIndex
import Theorems.hex_f8.hex_ec.Thm_GroundTheory_PAdicHodge_ACris_galB_algebraMap_padic
import Theorems.hex_e8.hex_94.Thm_GroundTheory_PAdicHodge_ACris_galB_mul
import Theorems.hex_4e.hex_42.Thm_GroundTheory_PAdicHodge_ACris_galB_one
import Theorems.hex_ec.hex_e0.Thm_GroundTheory_PAdicHodge_ACris_isDomain_bCris
import Theorems.hex_a5.hex_a7.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_galB_eigen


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
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
include hζ
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution [FiniteDimensional ℚ_[p] K]
    (H : Subgroup Gal(PadicAlgCl p/K)) [H.FiniteIndex] {b : BCris hε} (hb0 : b ≠ 0)
    (hb : ∀ σ ∈ H, ∃ q : ℚ_[p], galB hε σ b = algebraMap ℚ_[p] (BCris hε) q * b) : IsUnit b :=
  letI := isDomain_bCris hε hζ
  isUnit_of_eigen_of_finiteIndex (galB hε) (galB_one hε) (galB_mul hε) (algebraMap ℚ_[p] (BCris hε))
    (galB_algebraMap_padic hε) (fun _ hx h => isUnit_of_galB_eigen hε hζ hx h) H hb0 hb
end GroundTheory.PAdicHodge.ACris
