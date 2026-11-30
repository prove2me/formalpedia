-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.restPathTo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:57:13.978266+00:00
-- url     : https://prove2.me/submissions/09f1062e-9e4f-4d41-9f13-34bc69d64077

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange
import Theorems.hex_b3.hex_db.Thm_Formalism_MainNotions_G_ColumnFamilies_hstrip_iff
import Theorems.hex_84.hex_22.Thm_Formalism_MainNotions_G_ColumnFamilies_ext_of_lt
import Theorems.hex_bd.hex_1f.Thm_Formalism_MainNotions_G_ColumnFamilies_isV_of_lt
import Theorems.hex_d8.hex_da.Thm_Formalism_MainNotions_G_ColumnFamilies_Bn_of_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution : RestPathTo := by
  intro n N LL B P
  refine ⟨?_, ?_, ?_⟩
  · rw [ext_of_lt _ (Nat.succ_pos N)]; exact P.zero
  · intro i hi
    rw [ext_of_lt _ (Nat.lt_succ_of_le hi)]; exact P.dom _
  · intro i hi
    have hs := P.step ⟨i, hi⟩
    rw [isV_of_lt LL hi, Bn_of_lt B hi, ext_of_lt P.mu (show i < N + 1 by omega),
      ext_of_lt P.mu (show i + 1 < N + 1 by omega)]
    have e1 : (⟨i, hi⟩ : Fin N).castSucc = ⟨i, by omega⟩ := rfl
    have e2 : (⟨i, hi⟩ : Fin N).succ = ⟨i + 1, by omega⟩ := rfl
    rw [e1, e2] at hs
    split_ifs at hs ⊢ with hv
    · exact (hstrip_iff _ _ _).2 hs
    · exact (hstrip_iff _ _ _).2 hs
end Formalism.MainNotions.G.ColumnFamilies
