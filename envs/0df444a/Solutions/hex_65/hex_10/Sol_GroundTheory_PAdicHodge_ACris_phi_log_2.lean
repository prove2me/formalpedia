-- Prove2me | solution 2 for GroundTheory.PAdicHodge.ACris.phi_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:34:31.283028+00:00
-- url     : https://prove2.me/submissions/ba026fba-1384-490c-bd7c-b2d17bbc4b01

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_1c.hex_41.Def_GroundTheory_PAdicHodge_LogPowSeries
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Theorems.hex_88.hex_11.Thm_GroundTheory_PAdicHodge_ACris_span_p_le_comap_phi
import Theorems.hex_1e.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_phi_logTerm
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_log
import Theorems.hex_07.hex_b9.Thm_GroundTheory_PAdicHodge_ACris_log_eq_of_isAdicSum
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr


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
open _root_.WittVector Polynomial
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
variable {x : AInf K p}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (hx : x ∈ RingHom.ker θ) (hφ : φ x ∈ RingHom.ker θ) :
    phi K p (log hx) = log hφ :=
  (log_eq_of_isAdicSum (((isAdicSum_log hx).map (phi K p) span_p_le_comap_phi).congr
    (phi_logTerm hx hφ))).symm
end GroundTheory.PAdicHodge.ACris
