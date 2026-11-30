-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContM_iSup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:42:00.9944+00:00
-- url     : https://prove2.me/submissions/71a09e97-900e-4bfe-84c2-cf56a9846c0d

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_97.hex_be.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Cont_enat_le_of_forall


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
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution (m : ℕ∞) : ⨆ (k : ℕ) (_ : (k : ℕ∞) ≤ m), (k : ℕ∞) = m := by
  apply le_antisymm
  · exact iSup₂_le fun k hk => hk
  · exact Cont.enat_le_of_forall fun k hk => le_iSup₂_of_le k hk le_rfl
end Formalism.MainNotions.N.FrobeniusPowerSeries
