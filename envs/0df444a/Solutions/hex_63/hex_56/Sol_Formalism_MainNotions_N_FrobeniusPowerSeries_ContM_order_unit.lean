-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_order_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:42:04.235882+00:00
-- url     : https://prove2.me/submissions/67d3d696-3d96-4213-93fd-a5300443a1a3

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {K : Type*} [Field K] {w : K⟦X⟧} (hw : IsUnit w) : w.order = 0 := by
  obtain ⟨v, rfl⟩ := hw
  have h := order_mul (v : K⟦X⟧) (↑v⁻¹ : K⟦X⟧)
  rw [Units.mul_inv, order_one] at h
  exact (add_eq_zero.1 h.symm).1
end Formalism.MainNotions.N.FrobeniusPowerSeries
