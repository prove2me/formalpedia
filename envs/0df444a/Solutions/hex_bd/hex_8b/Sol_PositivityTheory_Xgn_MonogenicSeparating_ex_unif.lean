-- Prove2me | solution 1 for PositivityTheory.Xgn.MonogenicSeparating.ex_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T23:43:51.884955+00:00
-- url     : https://prove2.me/submissions/a3aafcec-96aa-4240-a412-44256dd86ecb

import Mathlib
import Definitions.hex_29.hex_9b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ExistsMonogenicSeparating

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.MonogenicSeparating
open Polynomial TensorProduct
namespace PositivityTheory.Xgn.MonogenicSeparating
theorem _root_.solution (E : Type) [Field E] [NumberField E] (P : Ideal (𝓞 E)) (hP : P.IsPrime) :
    ∃ π ∈ P, ∀ b ∈ P, ∃ t, t ∉ P ∧ π ∣ t * b := by
  by_cases hbot : P = ⊥
  · subst hbot
    refine ⟨0, Ideal.zero_mem _, fun b hb => ⟨1, ?_, ?_⟩⟩
    · rw [Ideal.mem_bot]
      exact one_ne_zero
    · rw [Ideal.mem_bot] at hb
      rw [hb, mul_zero]
  · obtain ⟨π, hπ1, hπ2⟩ := Ideal.exists_mem_pow_notMem_pow_succ P hbot hP.ne_top 1
    rw [pow_one] at hπ1
    have hle : Ideal.span {π} ≤ P := (Ideal.span_singleton_le_iff_mem P).mpr hπ1
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJP : ¬ J ≤ P := by
      intro hJ'
      apply hπ2
      have h2 : P ^ (1 + 1) = P * P := by rw [pow_succ, pow_one]
      have hmem : π ∈ Ideal.span {π} := Ideal.mem_span_singleton_self π
      rw [hJ] at hmem
      rw [h2]
      exact Ideal.mul_mono_right hJ' hmem
    obtain ⟨t, htJ, htP⟩ := SetLike.not_le_iff_exists.mp hJP
    refine ⟨π, hπ1, fun b hb => ⟨t, htP, ?_⟩⟩
    have hbt : b * t ∈ Ideal.span {π} := by
      rw [hJ]
      exact Ideal.mul_mem_mul hb htJ
    rw [Ideal.mem_span_singleton, mul_comm] at hbt
    exact hbt
end PositivityTheory.Xgn.MonogenicSeparating
