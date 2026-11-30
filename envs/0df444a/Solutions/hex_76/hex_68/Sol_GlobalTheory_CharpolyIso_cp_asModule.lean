-- Prove2me | solution 1 for GlobalTheory.CharpolyIso.cp_asModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:03.950695+00:00
-- url     : https://prove2.me/submissions/a9c456e7-16b1-4916-8d5f-36e9e408f7d8

import Mathlib
import Definitions.hex_e6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyLinearEquivOfCharpolyEq
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BrauerNesbittExistsEquivOfCharpolyEqHypotheses

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CharpolyIso
open Module Polynomial GlobalTheory.TraceIso
variable {k A : Type} [Field k] [Ring A] [Algebra k A]
namespace GlobalTheory.CharpolyIso
theorem _root_.solution {Γ V : Type} [Monoid Γ] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k Γ V) (a : MonoidAlgebra k Γ) :
    haveI : FiniteDimensional k ρ.asModule := ρ.asModuleEquiv.symm.finiteDimensional
    cp k ρ.asModule a = LinearMap.charpoly (ρ.asAlgebraHom a) := by
  haveI : FiniteDimensional k ρ.asModule := ρ.asModuleEquiv.symm.finiteDimensional
  unfold cp
  rw [← LinearEquiv.charpoly_conj ρ.asModuleEquiv.symm (ρ.asAlgebraHom a)]
  congr 1
end GlobalTheory.CharpolyIso
