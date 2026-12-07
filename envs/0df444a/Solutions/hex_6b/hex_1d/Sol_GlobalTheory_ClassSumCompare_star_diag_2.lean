-- Prove2me | solution 2 for GlobalTheory.ClassSumCompare.star_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:29:04.780129+00:00
-- url     : https://prove2.me/submissions/ed8c5bea-e1db-4823-8128-5dd204c56d97

import Mathlib
import Definitions.hex_f0.hex_bd.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AdelicNormWeight
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_8f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionFractionalIdealProperties
import Definitions.hex_8a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNatMulInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ClassSumCompare
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke.AdelicNormWeight
open scoped TensorProduct nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem solution (x : E) : star (diagE E x) = diagE E (IsCMField.complexConj E x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
