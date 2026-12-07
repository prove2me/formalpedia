-- Prove2me | solution 2 for GlobalTheory.CoefSpace.inner_HV
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:46:40.686724+00:00
-- url     : https://prove2.me/submissions/afb1613b-42a5-4b31-8fcc-907ace87938b

import Mathlib
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_ed.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousActP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefSpace
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open scoped ComplexOrder InnerProductSpace
variable {ι : Type} [Fintype ι] {n : ℕ}
variable (lam : ι → DomWeight n) (B : ι → GL (Fin n) ℂ)
theorem solution (x y : HV lam B) : inner ℂ x y = pairK lam (gramOf B) x y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
