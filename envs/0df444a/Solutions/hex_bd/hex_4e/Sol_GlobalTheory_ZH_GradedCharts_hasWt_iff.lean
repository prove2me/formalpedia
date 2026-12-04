-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.hasWt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:59:13.859266+00:00
-- url     : https://prove2.me/submissions/bc162c45-74d3-4e70-ae9c-78f8000c3123

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibre
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinates
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanRowsClassZeroEqInvariantStatement
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_7d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialFibreTestGeometricTestStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedChartsStatement
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Theorems.hex_cf.hex_9f.Thm_GlobalTheory_ZH_GradedCharts_mul_comp_hom
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GradedCharts
open GlobalTheory.ProjSpace GlobalTheory.ZJ Matrix
variable {S : Scheme.{0}} {H H' : Over S} [GrpObj H] [GrpObj H'] (e : H ≅ H') [IsMonHom e.hom]
  {X : Type} [AddCommGroup X] (i : splitTorus S X ⟶ H')
namespace GlobalTheory.ZH.GradedCharts
theorem _root_.solution (V : H'.left.Opens) (u : Γ(H'.left, V)) (χ : X) :
    HasWt (i ≫ e.inv) (e.hom.left ⁻¹ᵁ V) ((e.hom.left.app V).hom u) χ ↔ HasWt i V u χ := by
  have c : ∀ {Y : Over S} (a : Y.left ⟶ H.left) (b : Y.left ⟶ H'.left) (_ : a ≫ e.hom.left = b)
      (h : ⊤ ≤ a ⁻¹ᵁ e.hom.left ⁻¹ᵁ V) (h' : ⊤ ≤ b ⁻¹ᵁ V),
      (a.appLE _ ⊤ h).hom ((e.hom.left.app V).hom u) = (b.appLE V ⊤ h').hom u := by
    rintro Y a _ rfl h h'
    rw [Scheme.Hom.comp_appLE]
    rfl
  constructor
  · intro h Y t g k k'
    have e1 : (g ≫ e.inv).left ≫ e.hom.left = g.left := by
      rw [← Over.comp_left, Category.assoc, e.inv_hom_id, Category.comp_id]
    have e2 := mul_comp_hom e i t (g ≫ e.inv)
    rw [Category.assoc, e.inv_hom_id, Category.comp_id] at e2
    have := h Y t (g ≫ e.inv) (e1 ▸ k :  ⊤ ≤ (_ ≫ e.hom.left) ⁻¹ᵁ V) (e2 ▸ k' :  ⊤ ≤ (_ ≫ e.hom.left) ⁻¹ᵁ V)
    exact (c _ _ e2 _ k').symm.trans (this.trans (congrArg _ (c _ _ e1 _ k)))
  · intro h Y t g k k'
    have e2 := mul_comp_hom e i t g
    have k2 : ⊤ ≤ ((t ≫ i) * (g ≫ e.hom)).left ⁻¹ᵁ V := e2 ▸ k'
    rw [c _ (g ≫ e.hom).left rfl _ k, c _ _ e2 _ k2]
    exact h Y t (g ≫ e.hom) k k2
end GlobalTheory.ZH.GradedCharts
