-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegMoveProof.log_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T03:25:44.92353+00:00
-- url     : https://prove2.me/submissions/bf946073-7941-4e31-bc61-c89e08120844

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d8.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeUnderTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegMoveProof

theorem solution {a b c : ℝ} {k n : ℕ} (hkn : k ≤ n) (ha : 0 < a) (hb : 0 < b) (h : a ≤ c ^ k * b) :
    Real.log a ≤ n * Real.posLog c + Real.log b := by
  have hpos : 0 < c ^ k * b := lt_of_lt_of_le ha h
  have hck : c ^ k ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  have h1 : Real.log a ≤ Real.log (c ^ k * b) := Real.log_le_log ha h
  rw [Real.log_mul hck hb.ne', Real.log_pow] at h1
  have h2 : Real.log c ≤ Real.posLog c := by rw [Real.posLog_apply]; exact le_max_right _ _
  have h3 : (k:ℝ) * Real.log c ≤ k * Real.posLog c := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg k)
  have h4 : (k:ℝ) * Real.posLog c ≤ n * Real.posLog c :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) Real.posLog_nonneg
  linarith

