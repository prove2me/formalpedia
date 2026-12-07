-- Prove2me | solution 2 for UpperTheory.V.Ws.resQ_cyc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:15:53.200712+00:00
-- url     : https://prove2.me/submissions/63ae7ffd-4c46-41a9-ba0e-16f5eb22d4a4

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_d5.hex_bf.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_FrobeniusFields_ExistsResQ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {c : Coef l}
theorem solution (F : IntermediateField ℚ Ω) [NumberField F] (g : G F Ω) : cycZ ℚ Ω l (resQ F g) = cycZ F Ω l g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
