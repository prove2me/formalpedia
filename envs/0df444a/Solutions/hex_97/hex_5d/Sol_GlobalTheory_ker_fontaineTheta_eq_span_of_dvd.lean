-- Prove2me | solution 1 for GlobalTheory.ker_fontaineTheta_eq_span_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:07:33.255252+00:00
-- url     : https://prove2.me/submissions/0a83c6e3-4dbf-4b23-8a92-806f208e91c9

import Mathlib
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_ef.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerFontaineThetaEqSpanOfDistinguished
import Theorems.hex_07.hex_64.Thm_GlobalTheory_mem_span_of_step_adic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ideal WittVector
noncomputable section
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [Fact ¬IsUnit (p : R)] [IsAdicComplete (Ideal.span {(p : R)}) R], IsSMulRegular R (p : R) →
    ∀ ξ : WittVector p (PreTilt R p), fontaineTheta R p ξ = 0 →
    (∀ c : PreTilt R p, PreTilt.coeff 0 c = 0 → WittVector.constantCoeff ξ ∣ c) →
    RingHom.ker (fontaineTheta R p) = Ideal.span {ξ} := by
  intro p _ R _ _ _ hreg ξ hθξ hdiv
  ext x
  constructor
  · intro hx
    rw [RingHom.mem_ker] at hx
    refine mem_span_of_step_adic (p : WittVector p (PreTilt R p)) ξ
      (fun x => fontaineTheta R p x = 0) ?_ x hx
    intro x hx
    have hc : PreTilt.coeff 0 (x.coeff 0) = 0 := by
      rw [← mk_fontaineTheta, hx, map_zero]
    obtain ⟨d, hd⟩ := hdiv _ hc
    have hm : x - ξ * teichmuller p d ∈ span {(p : WittVector p (PreTilt R p))} := by
      rw [← ker_constantCoeff, RingHom.mem_ker, map_sub, map_mul]
      change x.coeff 0 - constantCoeff ξ * (teichmuller p d).coeff 0 = 0
      rw [teichmuller_coeff_zero, ← hd, sub_self]
    obtain ⟨z, hz⟩ := mem_span_singleton'.1 hm
    refine ⟨teichmuller p d, z, by linear_combination -hz, ?_⟩
    apply hreg
    change (p : R) * fontaineTheta R p z = (p : R) * 0
    rw [mul_zero, ← map_natCast (fontaineTheta R p) p, ← map_mul, mul_comm, hz, map_sub, map_mul,
      hx, hθξ, zero_mul, sub_zero]
  · intro hx
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hx
    rw [RingHom.mem_ker, map_mul, hθξ, mul_zero]
end GlobalTheory
