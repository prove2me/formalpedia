-- Prove2me | solution 1 for GlobalTheory.AnPairing.exists_val_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:26:30.203334+00:00
-- url     : https://prove2.me/submissions/2aa36220-992f-4772-920a-0a99f1b0ac7c

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_ac.hex_9c.Thm_GlobalTheory_AnPairing_val_eq
import Theorems.hex_00.hex_6e.Thm_GlobalTheory_CubeValues_ex_zero
import Theorems.hex_79.hex_74.Thm_GlobalTheory_FrameValue_genVal_ne_zero
import Theorems.hex_f5.hex_2a.Thm_GlobalTheory_GtDict_ex_zero
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_ce.hex_ce.Thm_GlobalTheory_toUnit_TF_comp_left
import Theorems.hex_ef.hex_df.Thm_P2M_GlobalTheory_GtDict_ex__b_left_00b18c753a3f
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution {k : ℕ} (v : d.A.V)
    (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D ℂ (d.ex₀ v).b) (DegPre.lineε k))) (hw : w.IsGen) :
    ∃ c : ℂ, c ≠ 0 ∧ (val w (base.left) pt (chartAt D.P.isLB)).val = toStalk (c * (fr d 0 ^ k * (fr d v.2 ^ k)⁻¹)) := by
  have hz : IsLift d.u (DegPre.lineφ D ℂ (d.ex₀ v).b) (𝟙 (Sp ℂ)) ![0, v.2] := fun i => by
    refine (Category.id_comp _).trans ?_
    fin_cases i
    · exact (toUnit_TF_comp_left _).trans (congrArg (·.left) d.ex_zero.symm)
    · exact d.ex₀_b_left v
  refine ⟨_, genVal_ne_zero D.P.isLB w hz,
    (val_eq D.P.isLB hw hz).trans (congrArg toStalk (congrArg₂ (· * ·) rfl ?_))⟩
  simp [Fin.prod_univ_two, DegPre.lineε]
end GlobalTheory.AnPairing
