-- Prove2me | solution 1 for GlobalTheory.CurveCompletion.exists_completion_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:14:12.880638+00:00
-- url     : https://prove2.me/submissions/e95c86c8-b42c-41c5-a152-ee899fc23763

import Mathlib
import Definitions.hex_36.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsBis
import Definitions.hex_6b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Target
import Definitions.hex_01.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowLeSpanPowSup
import Definitions.hex_06.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowerSeriesCompletionEmbedding
import Theorems.hex_4e.hex_c3.Thm_GlobalTheory_CurveCompletion_residue_exists
import Theorems.hex_72.hex_79.Thm_GlobalTheory_CurveCompletion_pow_le_span_sup
import Theorems.hex_f8.hex_e0.Thm_GlobalTheory_CurveCompletion_pow_not_mem
import Theorems.hex_48.hex_ee.Thm_GlobalTheory_CurveCompletion_exists_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.CurveCompletion
namespace GlobalTheory.CurveCompletion
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A] (Q : Ideal A),
    Q.IsMaximal → Q ≠ ⊥ → ∃ (σ : A →ₐ[k] PowerSeries k) (π : A), σ π = PowerSeries.X ∧
      Function.Injective σ ∧
      (∀ (m : ℕ) (u : A), u ∈ Q ^ m ↔ (PowerSeries.X : PowerSeries k) ^ m ∣ σ u) ∧
      ∀ (m : ℕ) (φ : PowerSeries k), ∃ u : A,
        (PowerSeries.X : PowerSeries k) ^ m ∣ φ - σ u := by
  intro k A _ _ _ _ _ _ _ Q hQ hQ0
  haveI : Q.IsPrime := hQ.isPrime
  obtain ⟨π, hπ1, hπ2⟩ := SetLike.exists_of_lt (Ideal.pow_succ_lt_pow hQ0 1)
  have hπ : π ∈ Q := by simpa using hπ1
  have hnot := pow_not_mem hQ0 hπ hπ2
  have hex := exists_approx (k := k) hπ (residue_exists k A Q hQ) (pow_le_span_sup hQ0 hπ hπ2)
  have hmem : ∀ (m : ℕ) (u : A),
      u ∈ Q ^ m ↔ (PowerSeries.X : PowerSeries k) ^ m ∣ serHom hex hπ hnot u := by
    intro m u
    have := mem_iff_dvd hex hπ hnot m u 0
    change u ∈ Q ^ m ↔ (PowerSeries.X : PowerSeries k) ^ m ∣ ser Q π hex u
    simpa using this
  refine ⟨serHom hex hπ hnot, π, ?_, ?_, hmem, ?_⟩
  · exact ser_eq hex hπ hnot π PowerSeries.X fun m => ⟨X, by simp, by simp⟩
  · rw [injective_iff_map_eq_zero]
    intro u hu
    have hall : ∀ m : ℕ, u ∈ Q ^ m := fun m => (hmem m u).mpr (by rw [hu]; exact dvd_zero _)
    have hbot := Ideal.iInf_pow_eq_bot_of_isDomain Q hQ.ne_top
    have : u ∈ ⨅ i, Q ^ i := Submodule.mem_iInf _ |>.mpr hall
    rw [hbot] at this
    exact (Submodule.mem_bot A).mp this
  · intro m φ
    refine ⟨aeval π (PowerSeries.trunc m φ), ?_⟩
    have h1 := (mem_iff_dvd hex hπ hnot m (aeval π (PowerSeries.trunc m φ))
      (PowerSeries.trunc m φ)).mp (by simp)
    have h2 : (PowerSeries.X : PowerSeries k) ^ m ∣ φ - (PowerSeries.trunc m φ : PowerSeries k) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro n hn
      rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, if_pos hn, sub_self]
    have := dvd_sub h2 h1
    rwa [sub_sub_sub_cancel_right] at this
end GlobalTheory.CurveCompletion
