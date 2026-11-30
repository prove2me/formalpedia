-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBound.neg_log_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:59:30.554215+00:00
-- url     : https://prove2.me/submissions/e490bd84-908e-4d4e-8357-df67d91851f9

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound

theorem solution {t a : ℝ} {k : ℕ} (ht : 0 ≤ t) (ha : 0 ≤ a) (h : 1 ≤ t ^ k * a) :
    -Real.log a ≤ k * Real.posLog t := by
  have ha0 : 0 < a := by
    rcases ha.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp at h; linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp at h
    have : 0 ≤ Real.log a := Real.log_nonneg h
    simp; linarith
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at h; simp [zero_pow hk.ne'] at h; linarith
  have h1 : 0 ≤ Real.log (t ^ k * a) := Real.log_nonneg h
  rw [Real.log_mul (by positivity) ha0.ne', Real.log_pow] at h1
  have h2 : Real.log t ≤ Real.posLog t := by rw [Real.posLog_apply]; exact le_max_right _ _
  have h3 : (k:ℝ) * Real.log t ≤ k * Real.posLog t := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  linarith

