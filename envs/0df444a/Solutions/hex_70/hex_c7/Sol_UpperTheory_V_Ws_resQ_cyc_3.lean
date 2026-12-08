-- Prove2me | solution 3 for UpperTheory.V.Ws.resQ_cyc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:00.188476+00:00
-- url     : https://prove2.me/submissions/639f7d36-5061-4bb8-94ce-f4e9e9403d5d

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold cycZ; try unfold resQ; first | rfl | ring | abel | norm_num | simp_all | grind)
