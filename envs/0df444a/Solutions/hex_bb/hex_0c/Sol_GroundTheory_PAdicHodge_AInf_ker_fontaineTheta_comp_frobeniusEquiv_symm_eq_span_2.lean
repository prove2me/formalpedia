-- Prove2me | solution 2 for GroundTheory.PAdicHodge.AInf.ker_fontaineTheta_comp_frobeniusEquiv_symm_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:45:56.479842+00:00
-- url     : https://prove2.me/submissions/03cc928f-514c-475f-b038-a4dd60e76480

import Mathlib
import Definitions.hex_7c.hex_cf.Def_GroundTheory_PAdicHodge_KerFontaineThetaCompFrobeniusEquivSymmPow
import Definitions.hex_63.hex_d7.Def_GroundTheory_PAdicHodge_AInfXi
import Theorems.hex_89.hex_cc.Thm_GroundTheory_PAdicHodge_AInf_frobeniusEquiv_xi
import Theorems.hex_92.hex_2c.Thm_GroundTheory_PAdicHodge_AInf_ker_fontaineTheta_eq_span_xi
import Theorems.hex_b2.hex_36.Thm_GroundTheory_PAdicHodge_AInf_ker_fontaineTheta_comp_frobeniusEquiv_symm_pow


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
open WittVector
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.AInf
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
namespace GroundTheory.PAdicHodge.AInf
theorem _root_.solution {ε : 𝒪♭}
    (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) :
    RingHom.ker ((fontaineTheta (normInteger K) p).comp ((φ).symm : AInf K p ≃+* AInf K p).toRingHom) =
      Ideal.span {∑ i ∈ Finset.range p, teichmuller p ε ^ i} := by
  have := ker_fontaineTheta_comp_frobeniusEquiv_symm_pow (ker_fontaineTheta_eq_span_xi hε hζ) 1
  rwa [pow_one, pow_one, frobeniusEquiv_xi] at this
end GroundTheory.PAdicHodge.AInf
