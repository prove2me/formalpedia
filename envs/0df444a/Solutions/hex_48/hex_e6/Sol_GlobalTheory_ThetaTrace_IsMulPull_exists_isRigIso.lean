-- Prove2me | solution 1 for GlobalTheory.ThetaTrace.IsMulPull.exists_isRigIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:04:09.398319+00:00
-- url     : https://prove2.me/submissions/d952734e-3312-4330-9135-49b38abd057b

import Mathlib
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_d7.hex_0f.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsThRule
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HkRelFrOfTransportIff
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull
import Definitions.hex_06.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalNormalisedMulByNatPullbackIso
import Definitions.hex_b9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftExistsUniqueGlobal
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_3e.hex_09.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsPointedOfIsHkIsog
import Theorems.hex_7e.hex_72.Thm_P2M_GlobalTheory_ThetaTrace_prod_iso__761635fd6d33
import Theorems.hex_22.hex_7c.Thm_GlobalTheory_ThetaTrace_isCarried_of_val
import Theorems.hex_bd.hex_f0.Thm_GlobalTheory_ThetaTrace_val_rigT
import Theorems.hex_46.hex_e9.Thm_GlobalTheory_ThetaTrace_isPointed_mulT
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_b8.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_mulN
import Theorems.hex_d1.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_twist_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open GlobalTheory GlobalTheory.ThetaTrace
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
variable (L : RigLB A) {Y : Scheme.{0}} {x x' : Y ⟶ S}
  (Ψ : (Over.mk x ⊗ A).left ⟶ (Over.mk x' ⊗ A).left) (k : ℤ)
variable {A L Ψ k}
variable {β : LB.Gen (isoLB A L Ψ k)} {s' : LB.Sec (LPow A L.L 1 (Over.mk x'))}
  {t t' : LB.Sec (LPow A L.L k (Over.mk x))} {U : ThetaGrp A L.L k (Over.mk x)}
namespace GlobalTheory.ThetaTrace
namespace IsMulPull
theorem _root_.solution {p : ℕ} {s : LB.Sec (LPow A L.L 1 (Over.mk x))}
    {s₁ : LB.Sec (LPow A L.L ((p : ℤ) ^ 2) (Over.mk x))} (h : IsMulPull A L p s s₁) :
    ∃ β, IsRigIso A L (mulT A (Over.mk x) p).left _ β ∧ IsCarried A L (mulT A (Over.mk x) p).left _ β s s₁ := by
  obtain ⟨α₀, α, g₀, n₀, cα, tw⟩ := h
  obtain ⟨β, hβ, hv⟩ := exists_gen L.isLB (φ' := isoφ A (mulT A (Over.mk x) p).left) (ε' := ![(p : ℤ) ^ 2, -1])
    (fun V _ h => by
      rw [prod_mulN p (snd (Over.mk x) A) h, prod_iso', ← Over.comp_left, mulT, lift_snd, ← Nat.cast_pow, zpow_natCast])
    (LB.pullGen L.L _ _ α₀ (snd (Over.mk x) A).left) (pullGen_isGen _ _ _ _ g₀ _)
  refine ⟨β, ⟨isPointed_mulT p, hβ, corr_of_val L.isLB fun z J hJ => ?_⟩, isCarried_of_val fun z J hJ => ?_⟩
  · have e := val_corr hJ n₀ (𝟙 _ ≫ x)
    rw [val_pull hJ, val_mul hJ, val_inv] at e
    have e₁ : ((𝟙 Y ≫ (ptSecT A (1 : Over.mk x ⟶ A)).left) ≫ (snd (Over.mk x) A).left) = (𝟙 _ ≫ x) ≫ eSec A := by
      rw [Category.assoc, Category.assoc, ← Over.comp_left, ptSecT, lift_snd]; rfl
    refine (val_pull hJ _ _ _).trans ((hv _ _ z J hJ).trans ((val_pull hJ _ _ _).trans ?_))
    refine (congrArg (fun q => val α₀ q z J) e₁).trans (e.trans (Eq.trans ?_ (val_mul hJ _ _ _).symm))
    exact congrArg₂ (· * ·) ((map_zpow _ _ _).trans (val_rigT (Over.mk x) _ (𝟙 Y) z hJ).symm)
      ((zpow_neg_one _).symm.trans (val_rigT (Over.mk x) _ (𝟙 Y) z hJ).symm)
  · rw [hv _ _ z J hJ, ← val_corr hJ cα]
    exact (twist_val tw _ z hJ).trans (mul_comm _ _)
end IsMulPull
end GlobalTheory.ThetaTrace
