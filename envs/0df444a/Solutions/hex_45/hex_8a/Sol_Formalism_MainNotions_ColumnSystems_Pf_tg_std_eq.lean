-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tg_std_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T08:49:03.641284+00:00
-- url     : https://prove2.me/submissions/b0c78df2-e89b-4c93-a1ea-269cab887a90

import Definitions.hex_60.hex_a9.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TgProdPlaces
import Definitions.hex_cb.hex_25.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_IoDVariableLastEqTopEnd
import Theorems.hex_54.hex_2d.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_stdPoly_eq
import Theorems.hex_6a.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_tg_mono_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}
variable (O : Type) [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (h2 : 2 ≤ numSeg X.TT) (L : LvDat C0 CE1 CE2 mu X β) (Std : MonH X)
    (h : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j) : Std = tgStdX h2 L := by
  have e : (monomial Std (1 : KK O) : RHH O X) = monomial (tgStdX h2 L) 1 := by
    rw [h, tg_mono_split O X h2]
    exact Finset.prod_congr rfl fun j _ => tg_stdPoly_eq O h2 L j
  exact MvPolynomial.monomial_left_injective (one_ne_zero) e
end Formalism.MainNotions.ColumnSystems.Pf
