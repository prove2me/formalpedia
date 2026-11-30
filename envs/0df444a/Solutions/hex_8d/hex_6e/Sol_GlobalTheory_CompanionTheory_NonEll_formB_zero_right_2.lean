-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.NonEll.formB_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T20:59:32.428757+00:00
-- url     : https://prove2.me/submissions/bc2f283e-4fce-4f49-b254-b1992650b925

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}

set_option maxHeartbeats 400000 in
theorem solution (D : GL (Fin n) ℂ) (x : Fin n → ℂ) : formB D x 0 = 0 := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [formB]; done)
  | (simp [formB] <;> ring)
  | (unfold formB <;> simp)
  | (simp only [formB] <;> rfl)
