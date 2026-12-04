-- Prove2me | solution 1 for GlobalTheory.ConjSplit.rt0_ne_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:50:02.073847+00:00
-- url     : https://prove2.me/submissions/9500b1de-4c4c-4941-b663-fd822084f3c9

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_e2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmEndomorphismCommConjugationStatement
import Definitions.hex_9e.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCmCurveHomOfPureTypeVectorStatement
import Definitions.hex_5a.hex_51.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CmEllipticCurveHomExistsPureTypeVectorStatement
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsConjSplitPointLatticeLinearMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ConjSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.ConjSplit
theorem _root_.solution : H.rt0 ≠ -H.rt0 := by
  intro h
  have h0 : H.rt0 = 0 := by linear_combination h / 2
  have := H.sqrt_neg_disc_sq
  rw [h0] at this
  have h1 : (H.d : ℂ) = 0 := by linear_combination this
  exact H.d_prime.pos.ne' (by exact_mod_cast h1)
end GlobalTheory.ConjSplit
