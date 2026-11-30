-- Prove2me | solution 1 for GlobalTheory.TranslMove.val_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:24:51.072945+00:00
-- url     : https://prove2.me/submissions/69aae148-983a-472a-a8e7-24d08ef814ed

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_96.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsUUOver
import Theorems.hex_84.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_of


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TranslMove
variable {X X' Y Y' : Scheme.{0}} {L₀ : LB X} {L₁ : LB X'} {F : X' ⟶ X}
namespace GlobalTheory.TranslMove
theorem _root_.solution {w : LB.Iso L₁ (L₀.pull F)} {K : Type} [Fintype K] {φ₁ : K → (Y' ⟶ X')} {φ₀ : K → (Y ⟶ X)}
    {ε : K → ℤ} {a : LB.Gen (LB.LinComb L₁ φ₁ ε)} {t : LB.Gen (LB.LinComb L₀ φ₀ ε)} {h : Y' ⟶ Y}
    (hc : ∀ k, φ₁ k ≫ F = h ≫ φ₀ k) (H : PMaps w φ₁ φ₀ ε a t h) {Z : Scheme.{0}} (r : Z ⟶ Y') {z : Z} {J₀ J}
    (hJ₀ : Good L₀ z J₀) (hJ : Good L₁ z J) :
    val t (r ≫ h) z J₀ = (∏ k, wv w z J₀ J (r ≫ φ₁ k) ^ ε k) * val a r z J := by
  rw [val_of t (r ≫ h) z J₀ (fun k => J₀ ((r ≫ φ₁ k) ≫ F)) (fun k => by rw [Category.assoc, ← hc, Category.assoc])]
  exact H Z r z _ _ (fun k => hJ₀ ((r ≫ φ₁ k) ≫ F)) (fun k => hJ (r ≫ φ₁ k))
end GlobalTheory.TranslMove
