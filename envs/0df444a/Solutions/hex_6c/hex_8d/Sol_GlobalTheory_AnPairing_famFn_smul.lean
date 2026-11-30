-- Prove2me | solution 1 for GlobalTheory.AnPairing.famFn_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:50:40.263177+00:00
-- url     : https://prove2.me/submissions/cc34583d-ad90-4e5b-9088-bbcb678533f2

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_90.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPhiEqShift
import Theorems.hex_a1.hex_bc.Thm_GlobalTheory_AnPairing_frAt_ne_zero
import Theorems.hex_ee.hex_ab.Thm_GlobalTheory_AnPairing_ptB_fst
import Theorems.hex_ac.hex_8f.Thm_GlobalTheory_AnPairing_sval_fam
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_05.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_DVR_sval_smul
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
theorem _root_.solution {k : ℕ} (ζ : ℂ) (s : Fam D ℂ k) (α : d.A.X) : famFn d (ζ • s) α = ζ • famFn d s α := by
  funext z
  have e := sval_smul ζ s (d.eX α) (ptB d z).left pt (good_chartAt D.P.isLB)
  have e₁ : (ptB d z).left ≫ (fst (TF (R := ℂ) ℂ) D.P.A).left = 𝟙 (Sp ℂ) := congrArg (·.left) (ptB_fst d z)
  have e₂ : gs (𝟙 (Sp ℂ)) pt ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ζ) = toStalk ζ :=
    gs_eq (𝟙 (Sp ℂ)) pt ⊤ trivial _
  rw [sval_fam, sval_fam, e₁] at e
  have e₃ := toStalk.injective (e.trans ((congrArg (· * _) e₂).trans (map_mul _ _ _).symm))
  rw [← _root_.mul_assoc ζ] at e₃
  exact mul_right_cancel₀ (by simp [frAt_ne_zero]) e₃
end GlobalTheory.AnPairing
