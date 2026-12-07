-- Prove2me | solution 1 for P2M_UpperTheory_GalN_V_end1W__01cad7cde719
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:13:24.205347+00:00
-- url     : https://prove2.me/submissions/62aa41d3-2991-4b2a-a687-515c1725dd7d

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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V UpperTheory.V.W UpperTheory.V.HV GlobalTheory.GalOfCusp Formalism.MainNotions.N Polynomial
variable {l : ℕ} [Fact l.Prime] {L Ω : Type} [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω]
variable {s : HidaSetting l L Ω} {V : s.Lev} {c : Coef l} {n : ℕ} {r : Resid V.frame c.O n}
variable (B : UniversalOrdinaryDeterminantRing r) (ι : Qbar l ≃+* ℂ) (J : Ideal B.B)
variable {B ι J}
namespace UpperTheory.GalN.V
theorem _root_.solution (h : ArithmeticPointDecomposition B ι J) : ArithmeticPointDecomposition B ι J := h
end UpperTheory.GalN.V
