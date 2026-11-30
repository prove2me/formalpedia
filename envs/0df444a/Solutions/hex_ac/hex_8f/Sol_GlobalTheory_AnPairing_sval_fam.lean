-- Prove2me | solution 1 for GlobalTheory.AnPairing.sval_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:53:57.127613+00:00
-- url     : https://prove2.me/submissions/b559b0da-f25b-4924-9d27-6849934d5734

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_a1.hex_bc.Thm_GlobalTheory_AnPairing_frAt_ne_zero
import Theorems.hex_88.hex_f0.Thm_GlobalTheory_AnPairing_sval_eq
import Theorems.hex_f5.hex_8b.Thm_P2M_GlobalTheory_AnPairing_isLift_fam__37d61b3e6f9d
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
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
theorem _root_.solution {k : ℕ} (s : Fam D ℂ k) (α : d.A.X) (z : Fin d.A.gB → ℂ) :
    sval (s.s (d.eX α)) (ptB d z).left pt (chartAt D.P.isLB) = toStalk (famFn d s α z *
      (fr d z ^ k * (fr d z)⁻¹ * fr d (z + d.A.ct α) * (fr d (d.A.ct α))⁻¹ * fr d 0)) := by
  refine (sval_eq D.P.isLB _ (isLift_famφ d α z)).trans (congrArg toStalk (congrArg₂ (· * ·) rfl ?_))
  simp [Fin.prod_univ_four, DegPre.famε, zpow_sub₀ (frAt_ne_zero d.u D.P.isLB z), div_eq_mul_inv]
end GlobalTheory.AnPairing
