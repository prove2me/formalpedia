-- Prove2me | solution 2 for GlobalTheory.SSRank.matRep_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:09:09.399666+00:00
-- url     : https://prove2.me/submissions/be35e354-dc83-4da1-a440-7df792f30e46

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SSRank
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial
attribute [instance] FRep.acg FRep.mod FRep.fd
variable {K : Type} [Field K] {Γ : Type} [Group Γ]
variable {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
theorem solution {n : ℕ} (b : Module.Basis (Fin n) K V) (ρ : Representation K Γ V) (g : Γ) :
    ((matRep b ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = LinearMap.toMatrix b b (ρ g) := by 
  rfl
