-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.span_periodT_eq_span_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:34:23.53542+00:00
-- url     : https://prove2.me/submissions/54cdf3c9-930b-44d0-b143-3b31c5dacf63

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_c6.hex_12.Def_GroundTheory_PAdicHodge_FontaineLemmaPeriod
import Theorems.hex_d8.hex_b5.Thm_GroundTheory_PAdicHodge_ACris_exists_periodT_eq_mu_mul_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1)
    (hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) ≠ 1) :
    Ideal.span {periodT (K := K) hε} =
      Ideal.span {algebraMap (AInf K p) (ACris K p) (AInf.mu ε)} := by
  obtain ⟨u, hu, ht⟩ := exists_periodT_eq_mu_mul_unit hε hζ
  rw [ht, Ideal.span_singleton_mul_right_unit hu]
end GroundTheory.PAdicHodge.ACris
