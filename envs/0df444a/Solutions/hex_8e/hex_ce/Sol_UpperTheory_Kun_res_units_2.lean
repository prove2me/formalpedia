-- Prove2me | solution 2 for UpperTheory.Kun.res_units
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:24:40.846801+00:00
-- url     : https://prove2.me/submissions/57051e40-d11a-45d6-8540-ac06e17cbf9e

import Definitions.hex_3c.hex_db.Def_Development_AutomorphicArithmetic_CupPullbacks_ConstCompSingle
import Definitions.hex_12.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicPropertiesStatement
import Definitions.hex_e5.hex_0f.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MapZeroS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.Kun
variable {R : Type} [CommRing R]
theorem solution {F : Shv R} {V U : Scheme.{0}} (g : V ⟶ U) (ε : ℤˣ) (x : Sec F U) : Sec.res g (ε • x) = ε • Sec.res g x := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
