-- Prove2me | solution 2 for GlobalTheory.SymDec.ordZ_inl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:43:08.111561+00:00
-- url     : https://prove2.me/submissions/074b0509-0e6c-4809-931e-96fb920ee5de

import Mathlib
import Definitions.hex_79.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemLevelIffSymmetricPositionEntryPattern
import Definitions.hex_e9.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_OnesRepresent
import Definitions.hex_51.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypeFrameConjugationDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SymDec
open GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
variable {k : Type} [Field k] {κ c : ℕ} (t : Type) [Fintype t] [DecidableEq t]
theorem solution (hc : 0 + c = c) (i : Fin κ) : ordZ t hc (Sum.inl i) = Sum.inl (Sum.inl (Sum.inl i)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
