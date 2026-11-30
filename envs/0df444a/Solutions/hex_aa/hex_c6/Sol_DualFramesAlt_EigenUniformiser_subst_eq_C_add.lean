-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.subst_eq_C_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:16:47.61015+00:00
-- url     : https://prove2.me/submissions/cb5d7f9b-6d31-49a2-813d-7288f82bc245

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
private theorem powerSeries_algHom_C_eq (α : PowerSeries O →ₐ[O] PowerSeries O) (c : O) : α (C c) = C c := by
  have h : (C c : PowerSeries O) = algebraMap O (PowerSeries O) c := by
    rw [Algebra.algebraMap_eq_smul_one, smul_eq_C_mul, mul_one]
  rw [h, AlgHom.commutes]
section Coordinate
variable {p : PowerSeries O} (hp0 : constantCoeff p = 0) (hp1 : IsUnit (coeff 1 p))
include hp0 hp1
end Coordinate
private theorem algHom_eq_C_constantCoeff_add_X_mul (α : PowerSeries O →ₐ[O] PowerSeries O) (f : PowerSeries O) :
    α f = C (constantCoeff f) + α X * α (mk fun n => coeff (n + 1) f) := by
  conv_lhs => rw [eq_X_mul_shift_add_const f]
  rw [map_add, map_mul, powerSeries_algHom_C_eq, add_comm]
end DualFramesAlt.EigenUniformiser
end

set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O]
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution {a : PowerSeries O} (ha : constantCoeff a = 0) (f : PowerSeries O) :
    PowerSeries.subst a f = C (constantCoeff f) +
      a * PowerSeries.subst a (mk fun n => coeff (n + 1) f) := by
  have ha' : HasSubst a := HasSubst.of_constantCoeff_zero' ha
  let α : PowerSeries O →ₐ[O] PowerSeries O := substAlgHom (R := O) ha'
  have hα : ∀ g : PowerSeries O, α g = PowerSeries.subst a g :=
    fun g => congrFun (coe_substAlgHom (R := O) ha') g
  rw [← hα, ← hα, algHom_eq_C_constantCoeff_add_X_mul α f, hα X, subst_X (R := O) ha']
end DualFramesAlt.EigenUniformiser
