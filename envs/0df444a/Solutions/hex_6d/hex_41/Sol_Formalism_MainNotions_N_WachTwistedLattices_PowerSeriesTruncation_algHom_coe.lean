-- Prove2me | solution 1 for Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.algHom_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:39:20.053823+00:00
-- url     : https://prove2.me/submissions/4a8382ce-44a6-450d-b929-80f408749d49

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Definitions.hex_70.hex_c3.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConstantCoeffAlgHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.WachTwistedLattices Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
variable {O : Type*} [CommRing O]
namespace Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
theorem _root_.solution (ψ : PowerSeries O →ₐ[O] PowerSeries O) (p : Polynomial O) :
    ψ (p : PowerSeries O) = Polynomial.aeval (ψ X) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.coe_add, map_add, hp, hq, map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, map_mul,
      map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    congr 1
    first
    | exact ψ.commutes c
    | (rw [← ψ.commutes c]; rfl)
    | simp [PowerSeries.algebraMap_eq]
end Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
