-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.NonEll.eigen_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:20:54.593206+00:00
-- url     : https://prove2.me/submissions/0edeed4c-226a-4da6-a36f-1cbdb02befe0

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

theorem solution (D : GL (Fin n) ℂ) {P : ℂ → Prop} {μ : ℂ} (h : P μ) :
    (endN D).eigenspace μ ≤ eigSum D P := by
  unfold eigSum
  exact le_iSup (fun μ' : {μ' : ℂ // P μ'} => (endN D).eigenspace (μ' : ℂ)) ⟨μ, h⟩

