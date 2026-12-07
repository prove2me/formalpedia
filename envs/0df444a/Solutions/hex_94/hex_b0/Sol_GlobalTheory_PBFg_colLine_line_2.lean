-- Prove2me | solution 2 for GlobalTheory.PBFg.colLine_line
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:45.908469+00:00
-- url     : https://prove2.me/submissions/e84c0920-e66e-4c76-9636-7ef445e259c0

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_41.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChainsIsStrictlyLE
import Definitions.hex_c0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturality
import Definitions.hex_ab.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfDiscreteSpaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.PBFg
open GlobalTheory.EtC
variable (q : ℕ) {E : Spc} {N : ℕ} (V : E ⟶ ofCat (glCat N)) (hE : Inv q E)
theorem solution (p : SimplexCategoryᵒᵖ) : colLine q hE p ≫ lineSp.line q = ptimes.snd (E.obj p) (Fib N) ≫ Fib.line N := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
