-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PB.constantCoeff_substAlgHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:50:20.953516+00:00
-- url     : https://prove2.me/submissions/6e1174c8-7465-415e-b2b2-6f5379d08a3a

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
section Ext
variable {R S : Type*} [CommRing R] [CommRing S]
end Ext
section Inj
variable {R : Type*} [CommRing R] [IsDomain R]
private theorem constantCoeff_algHom_apply_of_constantCoeff_X {R : Type*} [CommRing R] (ψ : R⟦X⟧ →ₐ[R] R⟦X⟧)
    (h0 : constantCoeff (ψ X) = 0) (F : R⟦X⟧) : constantCoeff (ψ F) = constantCoeff F := by
  obtain ⟨G, hG⟩ : (X : R⟦X⟧) ∣ F - C (constantCoeff F) := by
    rw [PowerSeries.X_dvd_iff, _root_.map_sub, PowerSeries.constantCoeff_C, sub_self]
  have hF : F = C (constantCoeff F) + X * G := by rw [← hG]; ring
  rw [hF]
  first
  | simp only [_root_.map_add, _root_.map_mul, powerSeries_algHom_C, h0, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, zero_mul, add_zero]
  | simp [powerSeries_algHom_C, h0]
end Inj
section Shift
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable (t : O) (ht : t ∈ IsLocalRing.maximalIdeal O)
include ht
end Shift
end Formalism.MainNotions.N.FrobeniusPowerSeries.PB
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.PB
theorem _root_.solution {R : Type*} [CommRing R] {a : R⟦X⟧} (ha0 : constantCoeff a = 0)
    (F : R⟦X⟧) :
    constantCoeff ((substAlgHom (HasSubst.of_constantCoeff_zero' ha0) : R⟦X⟧ →ₐ[R] R⟦X⟧) F) =
      constantCoeff F := by
  refine constantCoeff_algHom_apply_of_constantCoeff_X _ ?_ F
  rw [substAlgHom_X_eq]
  exact ha0
end Formalism.MainNotions.N.FrobeniusPowerSeries.PB
