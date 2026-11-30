-- Prove2me | solution 1 for GlobalTheory.AnPairing.val_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:39:42.804798+00:00
-- url     : https://prove2.me/submissions/1bc21324-519f-4a62-9502-96c913ec4bc9

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_ac.hex_9c.Thm_GlobalTheory_AnPairing_val_eq
import Theorems.hex_26.hex_50.Thm_GlobalTheory_FrameValue_frameProd_ne_zero
import Theorems.hex_5b.hex_88.Thm_GlobalTheory_FrameValue_le_wchart_chartAt
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_5d.hex_2f.Thm_GlobalTheory_frameProd_ne_zero
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_9c.hex_88.Thm_P2M_GlobalTheory_GtDict_gt__eq_580822ec292d
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AnPairing
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open FrameValue TwistedTheta
variable {O : Type} [CommRing O] [StarRing O] [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
  {D : DegPre ℂ} [Module O D.X] {oa : D.OAct O} (d : GtDict D oa)
namespace GlobalTheory.AnPairing
theorem _root_.solution (v : d.A.V) (α : d.A.X) :
    (val ((d.ex₀ v).s (d.eX α)) (base.left) pt (chartAt D.P.isLB)).val = toStalk (eTwoPi (v.1 α) *
      ((fr d (d.A.ct α + v.2))⁻¹ * fr d (d.A.ct α) * fr d v.2 * (fr d 0)⁻¹)) := by
  have hz : IsLift d.u (DegPre.gtφ D ℂ (d.ex₀ v).b (d.eX α)) (𝟙 (Sp ℂ)) ![d.A.ct α + v.2, d.A.ct α, v.2, 0] :=
    fun k => (Category.id_comp _).trans (d.gtφ_eq v α k)
  have h := le_wchart_chartAt D.P.isLB (DegPre.gtφ D ℂ (d.ex₀ v).b (d.eX α)) (𝟙 (Sp ℂ))
  refine (val_eq D.P.isLB ((d.ex₀ v).isGen _) hz).trans (congrArg toStalk (congrArg₂ (· * ·) ?_ ?_))
  · exact (div_eq_iff (FrameValue.frameProd_ne_zero hz _ h)).2 (d.chi_val v α _ h)
  · simp [Fin.prod_univ_four, DegPre.gtε]
end GlobalTheory.AnPairing
