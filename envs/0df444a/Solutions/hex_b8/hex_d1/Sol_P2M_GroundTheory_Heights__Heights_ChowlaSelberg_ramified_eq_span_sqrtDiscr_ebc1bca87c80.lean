-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChowlaSelberg_ramified_eq_span_sqrtDiscr_ebc1bca87c80
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:07:38.054885+00:00
-- url     : https://prove2.me/submissions/58c4e7bb-88ad-43d9-9d29-5f9e0a8fc20a

import Mathlib
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Definitions.hex_51.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_PWIdealPrimes
import Theorems.hex_69.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_ChowlaSelberg_absNorm_span_natCast_quadratic_bcbd7c0916c2
import Theorems.hex_ad.hex_f5.Thm_GroundTheory_Global_Quadratic_sqrtDiscr_ne_zero
import Theorems.hex_0e.hex_e4.Thm_P2M_GroundTheory_Global_Quadratic_sqrtDiscr_sq__1f3ae2067fd3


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
    (𝔭 : Ideal (𝓞 K)) [h𝔭 : 𝔭.IsPrime] (hN : (Ideal.absNorm 𝔭).Prime)
    (h2 : 𝔭 ^ 2 = Ideal.span {((Ideal.absNorm 𝔭 : ℕ) : 𝓞 K)}) :
    𝔭 = Ideal.span {sqrtDiscr K} := by
  set p := Ideal.absNorm 𝔭 with hp
  have h𝔭top : 𝔭 ≠ ⊤ := h𝔭.ne_top
  have hconj : ∀ x ∈ 𝔭, conjRing K x ∈ 𝔭 := by
    intro x hx
    have hx2 : x ^ 2 ∈ Ideal.span {(p : 𝓞 K)} := by
      rw [← h2]
      exact Ideal.pow_mem_pow hx 2
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hx2
    have hp𝔭 : (p : 𝓞 K) ∈ 𝔭 := by
      have : (p : 𝓞 K) ∈ 𝔭 ^ 2 := by
        rw [h2]
        exact Ideal.mem_span_singleton_self _
      exact Ideal.pow_le_self two_ne_zero this
    have hsq : (conjRing K x) ^ 2 ∈ 𝔭 := by
      have e : (conjRing K x) ^ 2 = conjRing K y * (p : 𝓞 K) := by
        rw [← map_pow, ← hy, map_mul, map_natCast]
      rw [e]
      exact Ideal.mul_mem_left _ _ hp𝔭
    exact h𝔭.mem_of_pow_mem 2 hsq
  have hres : ∀ x : 𝓞 K, ∃ n : ℤ, x - n ∈ 𝔭 := by
    intro x
    have hcard : Nat.card (𝓞 K ⧸ 𝔭) = p := by
      rw [hp, Ideal.absNorm_apply, Submodule.cardQuot_apply]
    have : Fact (Nat.card (𝓞 K ⧸ 𝔭)).Prime := ⟨hcard ▸ hN⟩
    have h1 : (1 : 𝓞 K ⧸ 𝔭) ≠ 0 := by
      rw [ne_eq, ← map_one (Ideal.Quotient.mk 𝔭), Ideal.Quotient.eq_zero_iff_mem]
      exact fun h ↦ h𝔭top ((Ideal.eq_top_iff_one _).2 h)
    have htop : AddSubgroup.zmultiples (1 : 𝓞 K ⧸ 𝔭) = ⊤ := by
      rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card
          (AddSubgroup.zmultiples (1 : 𝓞 K ⧸ 𝔭)) with h | h
      · exfalso
        apply h1
        have : (1 : 𝓞 K ⧸ 𝔭) ∈ AddSubgroup.zmultiples (1 : 𝓞 K ⧸ 𝔭) :=
          AddSubgroup.mem_zmultiples 1
        rw [h] at this
        exact (AddSubgroup.mem_bot).1 this
      · exact h
    have hx : Ideal.Quotient.mk 𝔭 x ∈ AddSubgroup.zmultiples (1 : 𝓞 K ⧸ 𝔭) := by
      rw [htop]
      trivial
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
    refine ⟨n, ?_⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← hn, map_intCast, zsmul_one, sub_self]
  have hsub : ∀ x : 𝓞 K, conjRing K x - x ∈ 𝔭 := by
    intro x
    obtain ⟨n, hn⟩ := hres x
    have hc := hconj _ hn
    rw [map_sub, map_intCast] at hc
    have := 𝔭.sub_mem hc hn
    rwa [sub_sub_sub_cancel_right] at this
  have hδ : sqrtDiscr K ∈ 𝔭 := by
    have e : sqrtDiscr K = intBasis K 0 * (conjRing K (intBasis K 1) - intBasis K 1) -
        intBasis K 1 * (conjRing K (intBasis K 0) - intBasis K 0) := by
      rw [sqrtDiscr]
      ring
    rw [e]
    exact 𝔭.sub_mem (𝔭.mul_mem_left _ (hsub _)) (𝔭.mul_mem_left _ (hsub _))
  have hnormsq : Ideal.absNorm (Ideal.span {sqrtDiscr K}) ^ 2 = d ^ 2 := by
    rw [← map_pow, Ideal.span_singleton_pow, sqrtDiscr_sq', hdisc, Int.cast_neg, Int.cast_natCast,
      Ideal.span_singleton_neg, absNorm_span_natCast_quadratic]
  have hnorm : Ideal.absNorm (Ideal.span {sqrtDiscr K}) = d :=
    Nat.pow_left_injective two_ne_zero hnormsq
  have hmax : (Ideal.span {sqrtDiscr K}).IsMaximal :=
    (Ideal.isPrime_of_irreducible_absNorm (hnorm ▸ hd)).isMaximal
      (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact sqrtDiscr_ne_zero K)
  exact (hmax.eq_of_le h𝔭top ((Ideal.span_singleton_le_iff_mem _).2 hδ)).symm
end GroundTheory.Heights₂.Heights.ChowlaSelberg
