-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_prime_cases_0cd15a1e610c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:24.654049+00:00
-- url     : https://prove2.me/submissions/be8cab12-4757-4388-b480-f497a922ce00

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Theorems.hex_69.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_span_natCast_quadratic_bcbd7c0916c2
import Theorems.hex_b8.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ramified_eq_span_sqrtDiscr_ebc1bca87c80

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ChowlaSelberg
open NumberField GroundTheory.Global.Quadratic
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
theorem _root_.solution {d : ℕ} (hd : d.Prime) (hdisc : discr K = -(d : ℤ))
    (𝔭 : Ideal (𝓞 K)) [h𝔭 : 𝔭.IsPrime] (h0 : 𝔭 ≠ ⊥) :
    (∃ a : 𝓞 K, 𝔭 = Ideal.span {a}) ∨
      ∃ p : ℕ, p.Prime ∧ Ideal.absNorm 𝔭 = p ∧ ∃ 𝔮 : Ideal (𝓞 K), 𝔮.IsPrime ∧
        Ideal.absNorm 𝔮 = p ∧ 𝔭 * 𝔮 = Ideal.span {(p : 𝓞 K)} ∧ 𝔮 ≠ 𝔭 := by
  have : 𝔭.IsMaximal := h𝔭.isMaximal h0
  obtain ⟨p, k, hk, hpmem, hpp, hNk⟩ := Ideal.exists_prime_and_absNorm_eq_pow 𝔭
  have hle : Ideal.span {(p : 𝓞 K)} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).2 hpmem
  have hdvdN : p ^ k ∣ p ^ 2 := by
    rw [← hNk, ← absNorm_span_natCast_quadratic (K := K)]
    exact Ideal.absNorm_dvd_absNorm_of_le hle
  have hk2 : k ≤ 2 := (Nat.pow_dvd_pow_iff_le_right hpp.one_lt).1 hdvdN
  obtain ⟨𝔮, h𝔮⟩ : 𝔭 ∣ Ideal.span {(p : 𝓞 K)} := Ideal.dvd_iff_le.2 hle
  have hN𝔮 : Ideal.absNorm 𝔭 * Ideal.absNorm 𝔮 = p ^ 2 := by
    rw [← map_mul, ← h𝔮, absNorm_span_natCast_quadratic]
  have hp0 : 0 < p := hpp.pos
  interval_cases k
  · rw [hNk, pow_one, sq] at hN𝔮
    have hq : Ideal.absNorm 𝔮 = p := Nat.eq_of_mul_eq_mul_left hp0 hN𝔮
    have h𝔮p : 𝔮.IsPrime := Ideal.isPrime_of_irreducible_absNorm (hq ▸ hpp)
    by_cases he : 𝔮 = 𝔭
    · left
      refine ⟨sqrtDiscr K, ramified_eq_span_sqrtDiscr hd hdisc 𝔭 (by rw [hNk, pow_one]; exact hpp) ?_⟩
      rw [hNk, pow_one, sq, h𝔮, he]
    · right
      exact ⟨p, hpp, by rw [hNk, pow_one], 𝔮, h𝔮p, hq, h𝔮.symm, he⟩
  · rw [hNk] at hN𝔮
    have hq : Ideal.absNorm 𝔮 = 1 := by
      have h' : p ^ 2 * Ideal.absNorm 𝔮 = p ^ 2 * 1 := by rw [mul_one]; exact hN𝔮
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp0 2) h'
    rw [Ideal.absNorm_eq_one_iff] at hq
    left
    exact ⟨p, by rw [h𝔮, hq, Ideal.mul_top]⟩
end GroundTheory.Heights₂.Heights.ChowlaSelberg
