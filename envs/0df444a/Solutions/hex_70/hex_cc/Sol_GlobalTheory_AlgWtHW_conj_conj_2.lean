-- Prove2me | solution 2 for GlobalTheory.AlgWtHW.conj_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:41:27.256478+00:00
-- url     : https://prove2.me/submissions/de7c315b-c704-4edc-a5d5-ecb8139771eb

import Mathlib
import Definitions.hex_e1.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolyRep
import Definitions.hex_00.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugateNeSelf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.L2.NG ReciprocityTheory.Aut Formalism.AUTREP Matrix
open GlobalTheory GlobalTheory.AlgWtHW
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
theorem solution (φ : L →+* ℂ) :
    ComplexEmbedding.conjugate (ComplexEmbedding.conjugate φ) = φ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
