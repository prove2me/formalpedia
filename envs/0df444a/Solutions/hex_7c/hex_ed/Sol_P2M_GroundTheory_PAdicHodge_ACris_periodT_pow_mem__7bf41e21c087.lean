-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_ACris_periodT_pow_mem__7bf41e21c087
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:52:22.831549+00:00
-- url     : https://prove2.me/submissions/c2d3c2d9-6407-4fca-98ca-f8c9b75dae60

import Mathlib
import Definitions.hex_7d.hex_b4.Def_GroundTheory_PAdicHodge_ACrisLog
import Definitions.hex_1c.hex_41.Def_GroundTheory_PAdicHodge_LogPowSeries
import Definitions.hex_0b.hex_63.Def_GroundTheory_PAdicHodge_ACrisPhi
import Theorems.hex_b0.hex_8f.Thm_GroundTheory_PAdicHodge_ACris_log_congr
import Theorems.hex_65.hex_10.Thm_GroundTheory_PAdicHodge_ACris_phi_log
import Theorems.hex_fd.hex_d0.Thm_GroundTheory_PAdicHodge_ACris_frobenius_mu
import Theorems.hex_16.hex_84.Thm_GroundTheory_PAdicHodge_ACris_phi_periodT
import Theorems.hex_95.hex_8c.Thm_GroundTheory_PAdicHodge_ACris_algebraMap_p_mem
import Theorems.hex_61.hex_6e.Thm_GroundTheory_PAdicHodge_ACris_periodT_pow_mem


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
theorem _root_.solution {ε : 𝒪♭} (hε : PreTilt.untilt ε = 1) : periodT hε ^ (p - 1) ∈ 𝔭 := by
  by_cases hζ : PreTilt.untilt ((_root_.frobeniusEquiv 𝒪♭ p).symm ε) = 1
  · set ε' := (_root_.frobeniusEquiv 𝒪♭ p).symm ε
    have hε' : ε = ε' ^ p := by
      have h := (_root_.frobeniusEquiv 𝒪♭ p).apply_symm_apply ε
      rw [_root_.frobeniusEquiv_apply, frobenius_def] at h
      exact h.symm
    have hμ : AInf.mu (K := K) ε = φ (AInf.mu ε') := by
      rw [frobenius_mu, AInf.mu, AInf.mu, hε', map_pow, add_sub_cancel]
    have hφ : φ (AInf.mu (K := K) ε') ∈ RingHom.ker θ := hμ ▸ mu_mem_ker hε
    have ht : periodT hε = algebraMap (ACrisZero K p) (ACris K p) (p : ACrisZero K p) *
        periodT (ε := ε') hζ := by
      rw [periodT, log_congr hμ _ hφ, ← phi_log (mu_mem_ker hζ) hφ, ← periodT, phi_periodT]
    have hmem : periodT hε ∈ 𝔭 := by
      rw [ht]
      exact Ideal.mul_mem_right _ _ (by simpa using algebraMap_p_mem (K := K) (p := p))
    exact Ideal.pow_mem_of_mem _ hmem _ (Nat.sub_pos_of_lt hp.out.one_lt)
  · exact periodT_pow_mem hε hζ
end GroundTheory.PAdicHodge.ACris
