-- Prove2me | solution 1 for GlobalTheory.ExpFieldCompare.expandsG_iff_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:13:58.738694+00:00
-- url     : https://prove2.me/submissions/86db87f7-fc1a-4452-a239-9bcd64f4db4a

import Mathlib
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_75.hex_47.Def_Development_AbelianVarietyTheory_BlockTheory_UniformisationCharts_BaseChangeCharts
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8f.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpandsFScale
import Theorems.hex_e9.hex_f9.Thm_GlobalTheory_ExpFieldCompare_comb_iff
import Theorems.hex_29.hex_a0.Thm_GlobalTheory_ExpFieldCompare_famComb_iff
import Theorems.hex_96.hex_5b.Thm_GlobalTheory_ExpFieldCompare_exists_fam_coord
import Theorems.hex_4e.hex_f8.Thm_GlobalTheory_FieldBaseChange_expandsG_iff
import Theorems.hex_9d.hex_f5.Thm_GlobalTheory_FieldBaseChange_expands_iff
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_FieldBaseChange_isExtension_termPull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ExpFieldCompare
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G)
  (F : Type) [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.ExpFieldCompare
theorem _root_.solution (k : ℕ) (v : GroupSec U F k) (s : Fam D.toPre F k) :
    U.ExpandsG F k v s ↔ ∃ (n : ℕ) (c : Fin n → F) (σ : Fin n → U.SecK k)
      (f : Fin n → Fam D.toPre (FractionRing R) k), (∀ i, U.Expands k (σ i) (f i)) ∧
      v = ∑ i, c i • extendSec U F k (σ i) ∧ IndefiniteRowSideFullHecke.BaseChangeCharts.FamComb D.toPre F k c f s := by
  refine (expandsG_iff U F k v s).trans ((comb_iff (expansionPairs U k) (genericSec U k) (genericTerm D k)
    (extendSec U F k) (termPull D.toPre (FractionRing R) F k) (isExtension_termPull D.toPre _ F k)
    (famProj D.toPre _ k) _ (expands_iff U k) v (fun α => famProj D.toPre F k α s)
    (exists_fam_coord D.toPre F k s)).trans ?_)
  refine exists₄_congr fun n c σ f => and_congr Iff.rfl (and_congr Iff.rfl (famComb_iff D.toPre F k c f s).symm)
end GlobalTheory.ExpFieldCompare
