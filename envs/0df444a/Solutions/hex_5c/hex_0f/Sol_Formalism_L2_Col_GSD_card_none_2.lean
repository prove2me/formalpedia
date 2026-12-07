-- Prove2me | solution 2 for Formalism.L2.Col.GSD.card_none
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:31:01.1532+00:00
-- url     : https://prove2.me/submissions/624ea6f3-19c4-49dc-af96-456b3336df04

import Definitions.hex_ba.hex_01.Def_Formalism_LocalToGlobal_Columns_RhoEqOfSmulEq
import Definitions.hex_fa.hex_ab.Def_Formalism_ThetaLiftIndependence_Statement
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.DivisionValues Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.L2.Col.GSD
variable (K)
theorem solution : Nat.card (MulAction.stabilizer ℤˣ (none : Option ℤˣ)) = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
