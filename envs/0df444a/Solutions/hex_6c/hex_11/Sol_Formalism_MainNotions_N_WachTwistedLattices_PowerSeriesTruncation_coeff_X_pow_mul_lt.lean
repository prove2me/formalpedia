-- Prove2me | solution 1 for Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation.coeff_X_pow_mul_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:39:35.15105+00:00
-- url     : https://prove2.me/submissions/a7770933-200c-47eb-af11-e3355d89d15d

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
theorem _root_.solution {n d : ℕ} (h : d < n) (p : PowerSeries O) :
    coeff d (X ^ n * p) = 0 := by
  first
  | rw [PowerSeries.coeff_X_pow_mul', if_neg (not_le.mpr h)]
  | (rw [mul_comm, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr h)])
  | simp [PowerSeries.coeff_X_pow_mul', not_le.mpr h]
end Formalism.MainNotions.N.WachTwistedLattices.PowerSeriesTruncation
