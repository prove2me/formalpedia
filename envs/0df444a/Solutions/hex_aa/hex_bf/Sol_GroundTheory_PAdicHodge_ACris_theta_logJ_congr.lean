-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.theta_logJ_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T15:52:37.815113+00:00
-- url     : https://prove2.me/submissions/4b2bc3bf-3c70-485f-af13-e8d91403e19d

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog
import Theorems.hex_0d.hex_fc.Thm_GroundTheory_PAdicHodge_ACris_span_p_le_comap_theta
import Theorems.hex_0f.hex_f9.Thm_GroundTheory_PAdicHodge_ACris_coe_theta_logTermJA
import Theorems.hex_52.hex_69.Thm_GroundTheory_PAdicHodge_ACris_isAdicSum_logJ
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
import Theorems.hex_53.hex_f3.Thm_GroundTheory_PAdicHodge_IsAdicSum_unique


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
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
variable [CharZero K]
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x y : AInf K p} (hx : x ∈ pdIdeal K p) (hy : y ∈ pdIdeal K p)
    (h : θ x = θ y) : theta K p (logJ hx) = theta K p (logJ hy) := by
  have h1 := (isAdicSum_logJ hx).map (theta K p) span_p_le_comap_theta
  have h2 := (isAdicSum_logJ hy).map (theta K p) span_p_le_comap_theta
  refine h1.unique (h2.congr fun n => Subtype.ext ?_)
  rw [coe_theta_logTermJA, coe_theta_logTermJA, h]
end GroundTheory.PAdicHodge.ACris
