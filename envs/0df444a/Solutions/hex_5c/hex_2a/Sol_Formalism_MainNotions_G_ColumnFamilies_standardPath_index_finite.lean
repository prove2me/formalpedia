-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.standardPath_index_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:54:37.163818+00:00
-- url     : https://prove2.me/submissions/cbe776f4-bb54-46bc-bfc7-98e39935b934

import Definitions.hex_64.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissiblePolynomialBasisProv
import Definitions.hex_bb.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_StandardPathBasisAnyRing
import Theorems.hex_c1.hex_12.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Top_pathIdxFinite
import Theorems.hex_0d.hex_5e.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathFrom
import Theorems.hex_48.hex_d9.Thm_Formalism_MainNotions_G_ColumnFamilies_restPathTo
import Theorems.hex_fd.hex_64.Thm_Formalism_MainNotions_G_ColumnFamilies_restStd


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
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (N n : ℕ) (LL : Letters (Fin N)) (B : Fin N → ℕ) :
    Finite {x : PPath n N LL B × (ℤ → Finset (Fin n)) // IsSt x.1.mu x.2} := by
  have := Formalism.InvariantFactorPaths.GelfandTsetlinBases.Top.pathIdxFinite n N (isV LL) (Bn B)
  exact Finite.of_equiv _ (e17 restPathTo restPathFrom restStd n N LL B).symm
end Formalism.MainNotions.G.ColumnFamilies
