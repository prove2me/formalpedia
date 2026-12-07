-- Prove2me | solution 2 for GlobalTheory.TensorValue.eval_eq_evalAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:56:24.770328+00:00
-- url     : https://prove2.me/submissions/97512bf0-c4db-4bb9-8256-c67afcd3fa51

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM
theorem solution {n : ℕ} {K : Type} [CommRing K] (v : Fin n × Fin n → K) (p : Pol n K) :
    eval v p = DualWeyl.evalAt (Matrix.of fun a s => v (a, s)) p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
