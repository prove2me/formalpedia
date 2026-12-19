-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.isUnit_of_galB_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:23:18.942074+00:00
-- url     : https://prove2.me/submissions/e4c30256-87d5-43cd-b6a0-4ac03692a402

import Mathlib
import Definitions.hex_ad.hex_71.Def_GroundTheory_PAdicHodge_BCrisRegularSenTate
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Theorems.hex_2b.hex_ef.Thm_GroundTheory_PAdicHodge_ACris_isUnit_of_forall_galB_eq_mul
import Theorems.hex_10.hex_15.Thm_GroundTheory_PAdicHodge_ACris_senTateCharacters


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
open Module
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.ACris
local notation "𝔹dR" => BDeRham (normInteger ℂ_[p]) p
variable {ε : PreTilt (normInteger ℂ_[p]) p} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[p]) p) p).symm ε) ≠ 1)
include hζ
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
    {b : BCris hε} (hb0 : b ≠ 0)
    (hb : ∀ σ : Gal(PadicAlgCl p/K), ∃ q : ℚ_[p], galB hε σ b = algebraMap ℚ_[p] (BCris hε) q * b) :
    IsUnit b :=
  isUnit_of_forall_galB_eq_mul hε hζ senTateCharacters hb0 hb
end GroundTheory.PAdicHodge.ACris
