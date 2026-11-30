-- Prove2me | solution 1 for TaoFivePrimes.rh_moments_320_enclosed_tight
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-27T22:32:03.321262+00:00
-- url     : https://prove2.me/submissions/058dfa2c-02b1-42f7-9c0e-36b125e00ee7

import Mathlib.Tactic
import Definitions.hex_c9.hex_0f.Def_TaoFivePrimes_RHMoments320
import Theorems.hex_d0.hex_1a.Thm_TaoFivePrimes_rh_moments_304_enclosed_tight
import Theorems.hex_75.hex_94.Thm_TaoFivePrimes_rh_extended_moment_rule_enclosure_tight
import Theorems.hex_4b.hex_86.Thm_TaoFivePrimes_rh_extended_moment_integer_rule_identity
import Theorems.hex_28.hex_de.Thm_TaoFivePrimes_rh_extended_moment_cached_rule_identity
import Theorems.hex_c7.hex_ac.Thm_TaoFivePrimes_rh_moment_304_305_rounding
import Theorems.hex_de.hex_1e.Thm_TaoFivePrimes_rh_moment_306_307_rounding
import Theorems.hex_27.hex_75.Thm_TaoFivePrimes_rh_moment_308_309_rounding
import Theorems.hex_5f.hex_76.Thm_TaoFivePrimes_rh_moment_310_311_rounding
import Theorems.hex_8a.hex_e1.Thm_TaoFivePrimes_rh_moment_312_313_rounding
import Theorems.hex_9d.hex_f5.Thm_TaoFivePrimes_rh_moment_314_315_rounding
import Theorems.hex_7c.hex_7a.Thm_TaoFivePrimes_rh_moment_316_317_rounding
import Theorems.hex_89.hex_2f.Thm_TaoFivePrimes_rh_moment_318_319_rounding

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Complex

private lemma rounding_all (j : ℕ) (h0 : 304≤j) (h1 : j<320) :
    let c := TaoFivePrimes_RHExtendedMomentData304to319.getD (j-304) 0
    c*(RHNextMomentInteger.denominator j:ℤ) ≤ 3*(10^64:ℤ)*RHNextMomentCached.numerator j ∧
    3*(10^64:ℤ)*RHNextMomentCached.numerator j < (c+1)*(RHNextMomentInteger.denominator j:ℤ) := by
  interval_cases j
  · simpa using TaoFivePrimes.rh_moment_304_305_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_304_305_rounding (⟨1,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_306_307_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_306_307_rounding (⟨1,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_308_309_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_308_309_rounding (⟨1,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_310_311_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_310_311_rounding (⟨1,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_312_313_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_312_313_rounding (⟨1,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_314_315_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_314_315_rounding (⟨1,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_316_317_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_316_317_rounding (⟨1,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_318_319_rounding (⟨0,by norm_num⟩:Fin 2)
  · simpa using TaoFivePrimes.rh_moment_318_319_rounding (⟨1,by norm_num⟩:Fin 2)

private lemma denominator_pos (j : ℕ) : 0<(RHNextMomentInteger.denominator j:ℝ) := by
  exact_mod_cast (show 0<RHNextMomentInteger.denominator j by
    unfold RHNextMomentInteger.denominator RHNextMomentInteger.weightDenominator
      RH14MomentEnclosureProof.CertifiedMomentWeights.denominator CertifiedFixedPoint.scale310
    positivity)

private lemma rule_rounding (j : ℕ) (h0 : 304≤j) (h1 : j<320) :
    |(TaoFivePrimes_RHExtendedMomentCachedRule j:ℝ)-
      (TaoFivePrimes_RHExtendedMomentData304to319.getD (j-304) 0:ℝ)/(10^64:ℝ)| ≤ 1/10^64 := by
  have h := rounding_all j h0 h1
  dsimp only at h
  let c := TaoFivePrimes_RHExtendedMomentData304to319.getD (j-304) 0
  let D := RHNextMomentInteger.denominator j
  let N := RHNextMomentCached.numerator j
  have hL : (c:ℝ)*(D:ℝ) ≤ 3*(10^64:ℝ)*(N:ℝ) := by exact_mod_cast h.1
  have hU : 3*(10^64:ℝ)*(N:ℝ) < ((c:ℝ)+1)*(D:ℝ) := by exact_mod_cast h.2
  have hD : 0<(D:ℝ) := denominator_pos j
  have low : (c:ℝ)/(10^64:ℝ) ≤ 3*(N:ℝ)/(D:ℝ) := by
    apply (le_div_iff₀ hD).2
    have := hL
    nlinarith only [this]
  have high : 3*(N:ℝ)/(D:ℝ) ≤ (c:ℝ)/(10^64:ℝ)+1/10^64 := by
    apply (div_le_iff₀ hD).2
    have := hU.le
    nlinarith only [this]
  have he : (TaoFivePrimes_RHExtendedMomentCachedRule j:ℝ)=3*(N:ℝ)/(D:ℝ) := by
    simp only [TaoFivePrimes_RHExtendedMomentCachedRule,N,D,Rat.cast_div,Rat.cast_mul,
      Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_natCast]
  rw [he]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem solution (j : ℕ) (hj : j<320) :
    |CertifiedGlobalMoments.moment j-TaoFivePrimes_RHMoments320 j| ≤ 17/10^50 := by
  by_cases h : j<304
  · have hh := TaoFivePrimes.rh_moments_304_enclosed_tight j h
    simpa [TaoFivePrimes_RHMoments320,h] using hh
  · have h0 : 304≤j := by omega
    have ha := TaoFivePrimes.rh_extended_moment_rule_enclosure_tight j
    rw [TaoFivePrimes.rh_extended_moment_integer_rule_identity,
      TaoFivePrimes.rh_extended_moment_cached_rule_identity] at ha
    have he : (CertifiedGlobalMoments.moment j:ℂ)-(TaoFivePrimes_RHExtendedMomentCachedRule j:ℂ)=
        ((CertifiedGlobalMoments.moment j-(TaoFivePrimes_RHExtendedMomentCachedRule j:ℝ):ℝ):ℂ) := by
      push_cast
      ring
    rw [he,Complex.norm_real,Real.norm_eq_abs] at ha
    have hr := rule_rounding j h0 hj
    rw [TaoFivePrimes_RHMoments320,if_neg h]
    calc
      |CertifiedGlobalMoments.moment j-
          (TaoFivePrimes_RHExtendedMomentData304to319.getD (j-304) 0:ℝ)/(10^64:ℝ)| =
        |(CertifiedGlobalMoments.moment j-(TaoFivePrimes_RHExtendedMomentCachedRule j:ℝ))+
          ((TaoFivePrimes_RHExtendedMomentCachedRule j:ℝ)-
            (TaoFivePrimes_RHExtendedMomentData304to319.getD (j-304) 0:ℝ)/(10^64:ℝ))| := by congr 1; ring
      _ ≤ |CertifiedGlobalMoments.moment j-(TaoFivePrimes_RHExtendedMomentCachedRule j:ℝ)|+
            |(TaoFivePrimes_RHExtendedMomentCachedRule j:ℝ)-
              (TaoFivePrimes_RHExtendedMomentData304to319.getD (j-304) 0:ℝ)/(10^64:ℝ)| := abs_add_le _ _
      _ ≤ 17/10^50 := by linarith
