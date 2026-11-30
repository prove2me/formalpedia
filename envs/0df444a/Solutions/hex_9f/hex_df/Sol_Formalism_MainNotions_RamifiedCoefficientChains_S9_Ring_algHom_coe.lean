-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.algHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:17:59.54563+00:00
-- url     : https://prove2.me/submissions/cbcb0ce8-c90b-4a92-994c-8476e0f4a76c

import Mathlib
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
private theorem algebraMap_powerSeries_self_eq_C {R : Type} [CommRing R] (a : R) :
    algebraMap R (PowerSeries R) a = PowerSeries.C a := by
  first
  | rfl
  | (rw [Algebra.algebraMap_eq_smul_one, PowerSeries.smul_eq_C_mul, mul_one])
  | simp [PowerSeries.algebraMap_apply']
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
theorem _root_.solution {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
    (φ : PowerSeries O →ₐ[O] A) (r : O[X]) :
    φ (r : PowerSeries O) = Polynomial.aeval (φ PowerSeries.X) r := by
  refine Polynomial.induction_on r (fun a => ?_) (fun p q hp hq => ?_) (fun n a _ => ?_)
  · rw [Polynomial.coe_C, Polynomial.aeval_C, ← algebraMap_powerSeries_self_eq_C, φ.commutes]
  · rw [Polynomial.coe_add, map_add, map_add, hp, hq]
  · rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, map_mul, map_pow,
      ← algebraMap_powerSeries_self_eq_C, φ.commutes, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
