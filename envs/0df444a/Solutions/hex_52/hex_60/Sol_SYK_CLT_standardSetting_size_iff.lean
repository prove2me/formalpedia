-- Prove2me | solution 1 for SYK.CLT.standardSetting_size_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:39:43.742773+00:00
-- url     : https://prove2.me/submissions/72d0135e-d415-47a3-b321-363c6845606f

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_0b.hex_54.Def_SYK_CLT_StandardModel

set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
namespace SYK.CLT
theorem _root_.solution {q : ℕ} (hq : Even q) (hq4 : 4 ≤ q) (N : ℕ) :
    (∃! n, (standardSetting q hq hq4).N n = N) ↔ Even N ∧ q ≤ N := by
  constructor
  · rintro ⟨n, hn, _⟩
    rw [← hn]
    exact ⟨(standardSetting q hq hq4).N_even n,
      (standardSetting q hq hq4).q_le_N n⟩
  · rintro ⟨hN, hqN⟩
    obtain ⟨k, hk⟩ := hN
    obtain ⟨j, hj⟩ := hq
    refine ⟨(N - q) / 2, ?_, ?_⟩
    · change q + 2 * ((N - q) / 2) = N
      omega
    · intro n hn
      change q + 2 * n = N at hn
      omega
end SYK.CLT
