-- Prove2me | solution 1 for GlobalTheory.GenericFreeness.exists_hasBasisAway_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:34:00.797785+00:00
-- url     : https://prove2.me/submissions/854f65ea-10a8-4321-bb62-3f8df6fee2d9

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_de.hex_87.Thm_GlobalTheory_GenericFreeness_quotientsFreeAway_of_finiteType
import Theorems.hex_f6.hex_dd.Thm_GlobalTheory_GenericFreeness_exists_hasBasisAway_of_finiteType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GlobalTheory.GenericFreeness
universe v
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
namespace GlobalTheory.GenericFreeness
theorem _root_.solution (A₀ : Type*) [CommRing A₀] [Algebra R A₀]
    [Algebra.FiniteType R A₀] (A : Type*) [CommRing A] [Algebra A₀ A] [Algebra.FiniteType A₀ A]
    {M : Type v} [AddCommGroup M] [Module R M] [Module A₀ M] [Module A M] [IsScalarTower R A₀ M]
    [IsScalarTower A₀ A M] [Module.Finite A M] (N : Submodule A₀ M) (hN : N.FG) :
    ∃ a : R, a ≠ 0 ∧ HasBasisAway a (N.restrictScalars R) ⊤ :=
  haveI : IsNoetherianRing A₀ := Algebra.FiniteType.isNoetherianRing R A₀
  quotientsFreeAway_of_finiteType (R := R) (A := A₀) exists_hasBasisAway_of_finiteType A M N hN
end GlobalTheory.GenericFreeness
