-- Prove2me | solution 1 for GainShareOpt.StochBalance.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T09:03:03.946346+00:00
-- url     : https://prove2.me/submissions/b10d7692-9694-42c3-b3c0-29e4651d3db7

import Mathlib
import Definitions.hex_e6.hex_b2.Def_GainShareOpt_StochBalance_CertFunctional
import Definitions.hex_b2.hex_e3.Def_GainShareOpt_StochBalance_Canonical

set_option autoImplicit false
open GainShareOpt.StochBalance

theorem solution (f : ℝ → ℝ) (hf : f ∈ F0) : canonicalL f ≤ min (Phi1 f) (Phi2 f) := by
  obtain ⟨_, _, hb⟩ := hf
  have hτ : 0 ≤ critTime f := by
    unfold critTime
    split_ifs
    · norm_num
    · exact Real.sInf_nonneg (fun x hx => hx.1.1)
  have hbdd : BddBelow {r | ∃ ℓ ψ ψt : ℝ, 0 ≤ ℓ ∧ 0 < ψ ∧ ψ ≤ 1 ∧ 0 ≤ ψt ∧ ψt ≤ ψ ∧
      r = canonicalTest f ℓ ψ ψt} := by
    refine ⟨0, ?_⟩
    rintro r ⟨ℓ, ψ, ψt, hl, hp, -, ht, htp, rfl⟩
    unfold canonicalTest
    apply div_nonneg _ hp.le
    have h1 : 0 ≤ ∫ z in (0:ℝ)..ℓ, Real.exp (-z) * f z :=
      intervalIntegral.integral_nonneg hl (fun z hz => mul_nonneg (Real.exp_pos _).le (hb z hz.1).1)
    have h2 : 0 ≤ ∫ z in ℓ..(ℓ + ψt), Real.exp (-z) :=
      intervalIntegral.integral_nonneg (by linarith) (fun z _ => (Real.exp_pos _).le)
    have h3 : 0 ≤ (ψ - ψt) * (1 - f (ℓ + ψt)) :=
      mul_nonneg (by linarith) (by linarith [(hb (ℓ + ψt) (by linarith)).2])
    linarith
  apply le_min
  · apply csInf_le hbdd
    refine ⟨critTime f, 1, 1, hτ, one_pos, le_rfl, zero_le_one, le_rfl, ?_⟩
    unfold canonicalTest Phi1
    have hI : ∫ z in critTime f..(critTime f + 1), Real.exp (-z)
        = Real.exp (-(critTime f)) - Real.exp (-(critTime f + 1)) := by
      rw [intervalIntegral.integral_comp_neg (fun z => Real.exp z), integral_exp]
    rw [hI]
    have : Real.exp (-(critTime f + 1)) = Real.exp (-(critTime f)) * Real.exp (-1) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  · apply le_csInf
    · exact ⟨_, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, by simpa using hτ, rfl⟩
    · rintro r ⟨ℓ, ψt, hl, ht, -, rfl⟩
      apply csInf_le hbdd
      refine ⟨ℓ, 1, ψt, hl.1, one_pos, le_rfl, ht.1, ht.2, ?_⟩
      unfold canonicalTest partialTest
      rw [div_one]
