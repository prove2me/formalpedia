-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.exists_phi_eq_p_mul_theta_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:09:37.642247+00:00
-- url     : https://prove2.me/submissions/0815cc29-7ef1-4796-bb3b-6f3cf20f82f6

import Mathlib
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_1b.hex_e5.Def_GroundTheory_PAdicHodge_FundamentalSeqSurj
import Theorems.hex_e0.hex_fa.Thm_GroundTheory_PAdicHodge_ACris_exists_untilt_eq_of_cp
import Theorems.hex_b8.hex_ff.Thm_GroundTheory_PAdicHodge_ACris_phi_logTeich
import Theorems.hex_eb.hex_7f.Thm_GroundTheory_PAdicHodge_ACris_theta_logTeich_sub_mem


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
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
local notation "θdR" => IsPerfectoidField.thetaBDeRhamPlusField (K := ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution (c : 𝒪) :
    ∃ u : ACris ℂ_[p] p, phi ℂ_[p] p u = (p : ACris ℂ_[p] p) * u ∧
      theta ℂ_[p] p u - (p : 𝒪) ^ 2 * c ∈ Ideal.span {(p : 𝒪) ^ 3} := by
  obtain ⟨x, hx⟩ := exists_untilt_eq_of_cp (1 + (p : 𝒪) ^ 2 * c)
  have h1 : PreTilt.untilt x - 1 = (p : 𝒪) ^ 2 * c := by rw [hx]; ring
  have hmem : PreTilt.untilt x - 1 ∈ Ideal.span {(p : 𝒪)} := by
    rw [h1, Ideal.mem_span_singleton']
    exact ⟨p * c, by ring⟩
  exact ⟨logTeich hmem, phi_logTeich hmem, theta_logTeich_sub_mem hmem h1⟩
end GroundTheory.PAdicHodge.ACris
