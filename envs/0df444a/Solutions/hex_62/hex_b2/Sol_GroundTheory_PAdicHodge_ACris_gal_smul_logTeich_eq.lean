-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.gal_smul_logTeich_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T00:45:50.994554+00:00
-- url     : https://prove2.me/submissions/65d2ac68-de55-4402-a261-43ad66e3e0b1

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_0a.hex_80.Thm_GroundTheory_PAdicHodge_ACris_gal_smul_logTeich
import Theorems.hex_f8.hex_fa.Thm_GroundTheory_PAdicHodge_ACris_logTeich_congr
import Theorems.hex_21.hex_89.Thm_GroundTheory_PAdicHodge_ACris_logTeich_mul_eq_add
import Theorems.hex_8b.hex_03.Thm_GroundTheory_PAdicHodge_ACris_periodT_epsPow
import Theorems.hex_95.hex_fb.Thm_GroundTheory_PAdicHodge_tiltGal_eq_mul_epsPow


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
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {K : IntermediateField ℚ_[p] (PadicAlgCl p)} {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1) (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1)
    {x : 𝒪♭} (hx0 : x ≠ 0)
    (hfix : ∀ σ : Gal(PadicAlgCl p/K),
      σ • ((PreTilt.untilt x : 𝒪) : ℂ_[p]) = ((PreTilt.untilt x : 𝒪) : ℂ_[p]))
    (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) (σ : Gal(PadicAlgCl p/K)) :
    σ • logTeich hx = logTeich hx + algebraMap (AInf ℂ_[p] p) (ACris ℂ_[p] p)
      (IsPerfectoidField.padicIntToWitt p (kummerCocycle hε hζ hx0 hfix σ)) * periodT hε := by
  have e := tiltGal_eq_mul_epsPow hε hζ hx0 hfix σ
  have h1 : PreTilt.untilt (x * epsPow hε (kummerCocycle hε hζ hx0 hfix σ)) - 1 ∈
      Ideal.span {(p : 𝒪)} := e ▸ untilt_tiltGal_sub_one_mem σ hx
  rw [gal_smul_logTeich, logTeich_congr e _ h1, logTeich_mul_eq_add hx (untilt_epsPow hε _) h1,
    periodT_epsPow]
end GroundTheory.PAdicHodge.ACris
