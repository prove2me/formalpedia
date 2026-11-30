-- Prove2me | solution 1 for Formalism.NOK.gaussValueContraction_proof_fact_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:46:17.894974+00:00
-- url     : https://prove2.me/submissions/643d2c24-8dea-4976-8e61-43350f7fd9db

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
import Theorems.hex_b9.hex_4b.Thm_Formalism_NOK_pow_mem_span_pair_pow
import Theorems.hex_1d.hex_4b.Thm_Formalism_CL_legendreBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : Rel1 := by
  intro A _ ℓ hℓ h3 X u B r
  have hLeg := Formalism.CL.legendreBound ℓ r
  have h3R : (3 : ℝ) ≤ ℓ := by exact_mod_cast h3
  have hd : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  set v := r + padicValNat ℓ r.factorial with hv
  set σ := ⌊(B : ℝ) / ((ℓ : ℝ) - 1)⌋₊ + 1 with hσ
  have hσB : (B : ℝ) / ((ℓ : ℝ) - 1) < σ := by
    rw [hσ]; push_cast; exact Nat.lt_floor_add_one _
  have hvR : (v : ℝ) * ((ℓ : ℝ) - 1) ≤ r * ℓ := by
    rw [hv]; push_cast; rwa [le_div_iff₀ hd] at hLeg
  have hσR : (B : ℝ) < σ * ((ℓ : ℝ) - 1) := by rwa [div_lt_iff₀ hd] at hσB
  have hmul : (ℓ - 1) * r + r = ℓ * r := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
  by_cases h1 : v ≤ σ
  · apply Ideal.mul_mem_right
    rw [show (ℓ : A) ^ σ = (ℓ : A) ^ (σ - v) * (ℓ : A) ^ v by
      rw [← pow_add, Nat.sub_add_cancel h1]]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  have hr : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · exfalso; apply h1; rw [hv, h0]; simp
    · exact h0
  by_cases h2 : B ≤ (ℓ - 1) * r
  · apply Ideal.mul_mem_left
    have e : (u * X * (X + (ℓ : A)) ^ (ℓ - 1)) ^ r
        = (u ^ r * X ^ (r - 1) * (X + (ℓ : A)) ^ ((ℓ - 1) * r - B)) * (X * (X + (ℓ : A)) ^ B) := by
      rw [mul_pow, mul_pow, ← pow_mul]
      conv_lhs => rw [show X ^ r = X ^ (r - 1) * X by rw [← pow_succ, Nat.sub_add_cancel hr],
        show (X + (ℓ : A)) ^ ((ℓ - 1) * r) = (X + (ℓ : A)) ^ ((ℓ - 1) * r - B) * (X + (ℓ : A)) ^ B by
          rw [← pow_add, Nat.sub_add_cancel h2]]
      ring
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  push Not at h1 h2
  have hlB : B < ℓ * r := by
    by_contra hh
    push Not at hh
    have hh' : (ℓ : ℝ) * r ≤ B := by exact_mod_cast hh
    have hlt : (v : ℝ) * ((ℓ : ℝ) - 1) < σ * ((ℓ : ℝ) - 1) := by nlinarith
    have : (v : ℝ) < σ := lt_of_mul_lt_mul_right hlt hd.le
    have : v < σ := by exact_mod_cast this
    omega
  have hkey : v ≤ σ + (ℓ * r - B) := by
    have hlr : (B : ℝ) < ℓ * r := by exact_mod_cast hlB
    have hlt : (v : ℝ) * ((ℓ : ℝ) - 1) < (σ + ((ℓ : ℝ) * r - B)) * ((ℓ : ℝ) - 1) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hlr.le) (by linarith : (0 : ℝ) ≤ ℓ - 2)]
    have hcast : ((σ + (ℓ * r - B) : ℕ) : ℝ) = (σ : ℝ) + ((ℓ : ℝ) * r - B) := by
      push_cast [Nat.cast_sub hlB.le]; ring
    have h' : (v : ℝ) < ((σ + (ℓ * r - B) : ℕ) : ℝ) := by
      rw [hcast]; exact lt_of_mul_lt_mul_right hlt hd.le
    exact_mod_cast h'.le
  have hXmem : X ∈ Ideal.span {(ℓ : A), X + (ℓ : A)} :=
    Ideal.mem_span_pair.mpr ⟨-1, 1, by ring⟩
  have hpow := pow_mem_span_pair_pow (ℓ : A) (X + (ℓ : A)) X (r - 1) (ℓ * r - B)
    (B - (ℓ - 1) * r) hXmem (by omega)
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hpow
  have hx : (u * X * (X + (ℓ : A)) ^ (ℓ - 1)) ^ r
      = u ^ r * X * (X + (ℓ : A)) ^ ((ℓ - 1) * r) * X ^ (r - 1) := by
    rw [mul_pow, mul_pow, ← pow_mul]
    conv_lhs => rw [show X ^ r = X ^ (r - 1) * X by rw [← pow_succ, Nat.sub_add_cancel hr]]
    ring
  rw [hx, ← hst]
  have e1 : (ℓ : A) ^ σ * (ℓ : A) ^ (ℓ * r - B) = (ℓ : A) ^ (σ + (ℓ * r - B) - v) * (ℓ : A) ^ v := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hkey]
  have e2 : (X + (ℓ : A)) ^ ((ℓ - 1) * r) * (X + (ℓ : A)) ^ (B - (ℓ - 1) * r) = (X + (ℓ : A)) ^ B := by
    rw [← pow_add, Nat.add_sub_cancel' h2.le]
  have e : (ℓ : A) ^ σ * (u ^ r * X * (X + (ℓ : A)) ^ ((ℓ - 1) * r) *
      (s * (ℓ : A) ^ (ℓ * r - B) + t * (X + (ℓ : A)) ^ (B - (ℓ - 1) * r)))
      = (u ^ r * X * s * (X + (ℓ : A)) ^ ((ℓ - 1) * r) * (ℓ : A) ^ (σ + (ℓ * r - B) - v)) *
          (ℓ : A) ^ v + ((ℓ : A) ^ σ * u ^ r * t) * (X * (X + (ℓ : A)) ^ B) := by
    linear_combination (u ^ r * X * s * (X + (ℓ : A)) ^ ((ℓ - 1) * r)) * e1 +
      ((ℓ : A) ^ σ * u ^ r * t * X) * e2
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
end Formalism.NOK
