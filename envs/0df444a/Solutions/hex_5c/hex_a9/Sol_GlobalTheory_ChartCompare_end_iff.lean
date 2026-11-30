-- Prove2me | solution 1 for GlobalTheory.ChartCompare.end_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:55:10.908406+00:00
-- url     : https://prove2.me/submissions/bfb0176a-6f8d-428f-893f-0f6606a77965

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_e1.hex_db.Thm_GlobalTheory_ChartCompare_subst_jIn
import Theorems.hex_57.hex_7f.Thm_GlobalTheory_ChartCompare_famEquiv_apply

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
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ} {κ : Type} [Fintype κ]
variable (j : JetPts t.G x0 d)
namespace GlobalTheory.ChartCompare
theorem _root_.solution (α : t.G ⟶ t.G) (φ : Germ.Pt S 1 d) :
    EndIs t.G x0 j α φ ↔ (∀ i, MvPowerSeries.constantCoeff (φ i) = 0) ∧
      ∀ m, famEquiv x0 t.G d j m ≫ α =
        homAt x0 (jetSubstP m fun p : Fin 1 × Fin d => psTrunc m (φ p.2)) ≫ famEquiv x0 t.G d j m := by
  refine and_congr_right fun _ => forall_congr' fun m => ?_
  rw [famEquiv_apply, hcomp, subst_jIn, Category.assoc]
  rfl
end GlobalTheory.ChartCompare
