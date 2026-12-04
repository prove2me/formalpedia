-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.phi_logTeich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:06:17.413956+00:00
-- url     : https://prove2.me/submissions/36863dfd-8c0c-45a0-a3d8-035dc3b23595

import Mathlib
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Theorems.hex_fc.hex_fc.Thm_GroundTheory_PAdicHodge_ACris_logJ_congr
import Theorems.hex_ea.hex_82.Thm_GroundTheory_PAdicHodge_ACris_logJ_one_add_pow
import Theorems.hex_d2.hex_7f.Thm_GroundTheory_PAdicHodge_ACris_phi_logJ
import Theorems.hex_fd.hex_d0.Thm_GroundTheory_PAdicHodge_ACris_frobenius_mu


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
open _root_.WittVector
open GroundTheory.PAdicHodge.ACris
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidField K p]
local notation "𝒪" => normInteger K
local notation "𝒪♭" => PreTilt (normInteger K) p
local notation "θ" => fontaineTheta (normInteger K) p
local notation "𝔸" => Localization.Away (p : AInf K p)
local notation "φ" => WittVector.frobeniusEquiv p (PreTilt (normInteger K) p)
local notation "𝔭" => Ideal.span {(p : ACris K p)}
local notation "𝔭₀" => Ideal.span {(p : ACrisZero K p)}
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {x : 𝒪♭} (hx : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)}) :
    phi K p (logTeich hx) = (p : ACris K p) * logTeich hx := by
  have h1 := one_add_pow_sub_one_mem_pdIdeal (mu_mem_pdIdeal hx)
  have hφ : φ (AInf.mu (K := K) x) ∈ pdIdeal K p := by rw [frobenius_mu]; exact h1
  rw [logTeich, phi_logJ _ hφ, logJ_congr (frobenius_mu x) hφ h1, logJ_one_add_pow]
end GroundTheory.PAdicHodge.ACris
