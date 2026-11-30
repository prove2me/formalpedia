-- Prove2me | solution 1 for GlobalTheory.AnPairing.cubN_ex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:03:31.562242+00:00
-- url     : https://prove2.me/submissions/91809dc8-53a0-40d4-8d54-f06a0465c42f

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_a1.hex_bc.Thm_GlobalTheory_AnPairing_frAt_ne_zero
import Theorems.hex_20.hex_df.Thm_GlobalTheory_AnPairing_th_ex
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
theorem _root_.solution (k : ℕ) (a b c : Fin d.A.gB → ℂ) :
    (cubN (th D (T := 𝟙_ (Over (Sp ℂ))) pt (chartAt D.P.isLB)) k (d.u.ex a) (d.u.ex b) (d.u.ex c)).val =
      toStalk (fr d (a + k • b + c) * (fr d (a + k • b))⁻¹ * (fr d (a + c))⁻¹ * fr d a *
        ((fr d (b + c))⁻¹ * fr d b * fr d c * (fr d 0)⁻¹) ^ k) := by
  have n := frAt_ne_zero d.u D.P.isLB
  induction k with
  | zero =>
    have := n (a + c)
    have := n a
    refine (map_one toStalk).symm.trans (congrArg toStalk ?_)
    simp only [zero_smul, add_zero]
    field_simp
  | succ k ih =>
    rw [cubN, Finset.prod_range_succ, Units.val_mul, ← ex_nsmul, ← d.u.ex_add]
    refine (congrArg₂ (· * ·) ih (th_ex d _ _ _)).trans ((map_mul toStalk _ _).symm.trans (congrArg toStalk ?_))
    have := n (a + k • b + c)
    have := n (a + k • b)
    rw [succ_nsmul, ← add_assoc a, pow_succ]
    field_simp
end GlobalTheory.AnPairing
