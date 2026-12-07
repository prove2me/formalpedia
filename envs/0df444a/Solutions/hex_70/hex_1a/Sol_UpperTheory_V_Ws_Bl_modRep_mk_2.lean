-- Prove2me | solution 2 for UpperTheory.V.Ws.Bl.modRep_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:03:01.947592+00:00
-- url     : https://prove2.me/submissions/b340599d-9d2c-4e2a-8601-25caf0f4072f

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_78.hex_1e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_EntryMem
import Definitions.hex_70.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SymplecticGSp4_SgnMulSelf
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_BlockMatrixPlaces_BlockDiagonalOrdinaryGSpRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement
open UpperTheory UpperTheory.V UpperTheory.V.Ws UpperTheory.V.Ws.Bl
variable (A : Type) [CommRing A] [IsLocalRing A] (T : Type) [AddCommGroup T] [Module A T]
variable {A T} {Γ : Type} [Group Γ] (ρ : Representation A Γ T)
theorem solution (n : ℕ) (g : Γ) (x : T) : modRep ρ n g ((lev A T n).mkQ x) = (lev A T n).mkQ (ρ g x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
