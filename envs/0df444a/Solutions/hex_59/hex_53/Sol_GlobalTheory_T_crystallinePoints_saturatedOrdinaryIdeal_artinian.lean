-- Prove2me | solution 1 for GlobalTheory.T.crystallinePoints_saturatedOrdinaryIdeal_artinian
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:41:17.645342+00:00
-- url     : https://prove2.me/submissions/2333b977-23db-4420-abb0-59a472f4a3a3

import Mathlib
import Definitions.hex_f1.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallinePointsSaturatedOrdinaryIdealArtinian
import Definitions.hex_7a.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_Imports
import Definitions.hex_36.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_CrystallinePointsSaturatedOrdinaryIdealArtinianStatement
import Theorems.hex_2e.hex_89.Thm_GlobalTheory_OrdLoc_crPts_IY


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsAdicComplete (maximalIdeal O) O] (D : Dat3 l O) (U : D.Univ), GlobalTheory.OrdLoc.CrPts D U (GlobalTheory.OrdLoc.IY D U) := by
  first | exact @GlobalTheory.OrdLoc.crPts_IY | exact GlobalTheory.OrdLoc.crPts_IY | (intros; apply GlobalTheory.OrdLoc.crPts_IY <;> assumption)
end _root_.GlobalTheory.T
