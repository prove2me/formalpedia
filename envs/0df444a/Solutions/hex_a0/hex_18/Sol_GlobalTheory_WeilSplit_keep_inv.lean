-- Prove2me | solution 1 for GlobalTheory.WeilSplit.keep_inv
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:16:59.359636+00:00
-- url     : https://prove2.me/submissions/db8f41a6-81ee-4f74-b6e4-5078d3cac5c2

import Mathlib
import Definitions.hex_a7.hex_e1.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SplitSumStabLattice
import Definitions.hex_e1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitPlaceWeilRepLatticeVacuumCharacter
import Definitions.hex_60.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepSchrodingerModelHalfSubstitution
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_48.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulCutSubOneEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilSplit
variable {R : Type} [CommRing R]
theorem solution {n : Type} [Fintype n] [DecidableEq n] (p : (n → R) → Prop) (g : GL n R)
    (h : ∀ y, p y ↔ p (g.val.mulVec y)) (y : n → R) : p y ↔ p ((g⁻¹).val.mulVec y) := by
  rw [h ((g⁻¹).val.mulVec y), Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
