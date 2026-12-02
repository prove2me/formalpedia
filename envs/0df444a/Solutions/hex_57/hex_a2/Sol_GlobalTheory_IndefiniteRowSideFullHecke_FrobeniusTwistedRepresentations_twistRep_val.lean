-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations.twistRep_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:06:13.621941+00:00
-- url     : https://prove2.me/submissions/214b10a5-d8d4-4c03-996d-430705925067

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4f.hex_b3.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_FrobeniusRankParts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
variable {Γ : Type} [Group Γ] {O : Type} [CommRing O] {a : ℕ}
namespace GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
theorem _root_.solution (ρ : Γ →* GL (Fin a) O) (ξ : Γ →* Oˣ) (g : Γ) :
    ((twistRep ρ ξ g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O) =
      (ξ g : O) • ((ρ g : GL (Fin a) O) : Matrix (Fin a) (Fin a) O) := by
  change Matrix.scalar (Fin a) (ξ g : O) * _ = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
end GlobalTheory.IndefiniteRowSideFullHecke.FrobeniusTwistedRepresentations
