-- Prove2me | solution 1 for GlobalTheory.ArcModel.tauVal_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:45:26.168903+00:00
-- url     : https://prove2.me/submissions/d9a82ba4-9c95-4754-981f-b35fee3c79ed

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyFiniteRootsOfBimul
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_33.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharactersStatement
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRingHomLift
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_ArcModel_jFK_comp_point
import Theorems.hex_1b.hex_6e.Thm_GlobalTheory_ArcModel_genVal_tau
import Theorems.hex_fd.hex_b4.Thm_GlobalTheory_ArcModel_isLift_tau
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_29.hex_7b.Thm_GlobalTheory_FrameValue_genVal_corr
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_FrameValue_genVal_cube_of_face
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_FrameValue_genVal_mul
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_FrameValue_genVal_pull
import Theorems.hex_02.hex_77.Thm_GlobalTheory_FrameValue_isLift_cube
import Theorems.hex_cc.hex_90.Thm_GlobalTheory_FrameValue_prod_thK
import Theorems.hex_dc.hex_a9.Thm_GlobalTheory_FrameValue_sum_three
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcModel
open FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable (D : Out.DegPre ℂ) {g : ℕ} (u : HolUnif D.P.A D.P.L g) (ct : D.X →+ (Fin g → ℂ))
variable {D u ct}
variable {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.ArcModel
theorem _root_.solution (h : u.IsAH Hm χ) (hr : u.IsRig D.rig) (hc : ∀ x, u.ex (ct x) = D.c x) (hb : D.TauBimult)
    (a a' b : D.X) : tauVal D u ct (a + a') b = tauVal D u ct a b * tauVal D u ct a' b := by
  have hp : Out.jFK (R := ℂ) ℂ ≫ D.pt3 a a' b = (CubeValues.pt3 u ![ct a, ct a', ct b]).left := by
    rw [← jFK_comp_point]
    simp only [CubeValues.pt3, comp_lift, Out.DegPre.pt3, ← hc]
    rfl
  have e := genVal_corr (u := u) D.P.isLB (hb a a' b) (y := Out.jFK (R := ℂ) ℂ)
    (z := Sum.elim (tauLift D ct (a + a') b) (cubeLift ![ct a, ct a', ct b]))
    (z' := Sum.elim (tauLift D ct a b) (tauLift D ct a' b))
    (by
      rintro (k | k)
      · exact isLift_tau hc _ _ k
      · change _ ≫ _ ≫ _ = _
        rw [← Category.assoc, hp]
        exact isLift_cube u _ k)
    (by
      rintro (k | k)
      exacts [isLift_tau hc _ _ k, isLift_tau hc _ _ k])
    (fun f => by
      have := prod_thK (fun I => f (∑ i ∈ I, ![ct a, ct a', ct b] i))
      simp only [(sum_three _).1, (sum_three _).2.1, (sum_three _).2.2.1, (sum_three _).2.2.2] at this
      refine (Fintype.prod_sum_type _).trans ((congrArg (_ * ·) this).trans ?_)
      simp [tauLift, Fintype.prod_sum_type]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_inv]
      abel)
  replace e := (genVal_mul _ _ _ _ _).symm.trans (e.trans (genVal_mul _ _ _ _ _))
  have s := genVal_cube_of_face D.P.isLB h D.cub.t D.cub.isGen (D.cub.face 0) ![ct a, ct a', ct b]
  rw [← hp] at s
  replace s := (genVal_pull _ _ _ _ _).trans s
  rw [← genVal_tau hr, ← genVal_tau hr, ← genVal_tau hr]
  exact (_root_.mul_one _).symm.trans ((congrArg _ s.symm).trans e)
end GlobalTheory.ArcModel
