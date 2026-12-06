-- Prove2me | solution 1 for P2M_UpperTheory_GalN_V_pureW__47a6a18c6c67
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:06:44.708623+00:00
-- url     : https://prove2.me/submissions/08b26165-5bb8-4d83-97d1-8eb91dc7fec3

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_eb.hex_51.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ArithmeticPointClassicality
import Definitions.hex_4e.hex_14.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_ArithmeticPointDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
theorem solution {ι : PadicAlgCl l ≃+* ℂ} {r : G ℚ Ω →* M4 (PadicAlgCl l)} (h : PureW ι r) : PureW ι r := by
  exact h
