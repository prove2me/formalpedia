-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.mult_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:48:31.534967+00:00
-- url     : https://prove2.me/submissions/372703e2-548d-4f83-b6fe-1a639896da12

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_e9.hex_26.Thm_GlobalTheory_TorusExtChar_corr_of_genVal
import Theorems.hex_fb.hex_55.Thm_GlobalTheory_TorusExtChar_isLift_mult
import Theorems.hex_3c.hex_49.Thm_P2M_GlobalTheory_TorusExtChar_isLift_mult__45b1e4be7305
import Theorems.hex_2c.hex_6c.Thm_GlobalTheory_TorusExtChar_prod_mult
import Theorems.hex_c1.hex_8f.Thm_GlobalTheory_TorusExtChar_genVal_mult
import Theorems.hex_29.hex_7b.Thm_GlobalTheory_FrameValue_genVal_corr
import Theorems.hex_c7.hex_c6.Thm_GlobalTheory_FrameValue_genVal_mul
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
variable {D : Out.DegPre ℂ} {g : ℕ} (u : HolUnif D.P.A D.P.L g)
variable {u} {ct : D.X →+ (Fin g → ℂ)}
namespace GlobalTheory.TorusExtChar
theorem _root_.solution {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ} (h : u.IsAH Hm χ) (hc : ∀ x, u.ex (ct x) = D.c x)
    (z : Fin g → ℂ) (s : ∀ x, LB.Gen (LB.LinComb D.P.L (Out.DegPre.gtφ D ℂ (pt u z) x) Out.DegPre.gtε))
    (hs : ∀ x, (s x).IsGen) (x x' : D.X) :
    LB.Gen.Corr D.P.L _ _ _ _ (LB.mulGen D.P.L _ _ _ _ (s (x + x'))
      (Out.DegPre.cubAt D ℂ (Out.DegPre.cF D ℂ x) (Out.DegPre.cF D ℂ x') (pt u z)))
      (LB.mulGen D.P.L _ _ _ _ (s x) (s x')) ↔
    genVal u D.P.isLB (Y := Sp ℂ) (s (x + x')) (𝟙 _) ![ct (x + x') + z, ct (x + x'), z, 0] =
      genVal u D.P.isLB (Y := Sp ℂ) (s x) (𝟙 _) ![ct x + z, ct x, z, 0] *
        genVal u D.P.isLB (Y := Sp ℂ) (s x') (𝟙 _) ![ct x' + z, ct x', z, 0] := by
  have a := genVal_mult h hc z x x' (s (x + x'))
  have b : genVal u D.P.isLB (Y := Sp ℂ) (LB.mulGen D.P.L _ _ _ _ (s x) (s x')) (𝟙 _)
      (Sum.elim ![ct x + z, ct x, z, 0] ![ct x' + z, ct x', z, 0]) =
      genVal u D.P.isLB (Y := Sp ℂ) (s x) (𝟙 _) ![ct x + z, ct x, z, 0] *
        genVal u D.P.isLB (Y := Sp ℂ) (s x') (𝟙 _) ![ct x' + z, ct x', z, 0] := genVal_mul D.P.isLB _ _ _ _
  have p := prod_mult (ct x) (ct x') z
  rw [← map_add] at p
  have g₁ := DVR.mulGen_isGen _ _ _ _ _ _ _ (hs (x + x')) (DVR.pullGen_isGen D.P.L (thφ D.P.A (x3 D.P.A)) thε D.cub.t
    D.cub.isGen (lift (Out.DegPre.cF D ℂ x) (lift (Out.DegPre.cF D ℂ x') (pt u z))).left)
  have g₂ := DVR.mulGen_isGen _ _ _ _ _ _ _ (hs x) (hs x')
  exact ⟨fun hm => a.symm.trans ((genVal_corr D.P.isLB hm (isLift_mult hc z x x') (isLift_mult' hc z x x') p).trans b),
    fun e => corr_of_genVal D.P.isLB g₁ g₂ (isLift_mult hc z x x') (isLift_mult' hc z x x') p
      (a.trans (e.trans b.symm))⟩
end GlobalTheory.TorusExtChar
