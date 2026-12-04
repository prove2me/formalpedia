-- Prove2me | solution 1 for GlobalTheory.PsiCompare.levelOneEq_of_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T19:49:55.539099+00:00
-- url     : https://prove2.me/submissions/f2712934-b9ed-46e6-b2a7-134e064b0bfd

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_38.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsAtTransport
import Definitions.hex_64.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HasBasisOfBasis
import Definitions.hex_1b.hex_74.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombEqZeroIffExpansionCombEqZero
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralOfPullAl
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_c0.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTrivialisationsCorrespond
import Theorems.hex_c2.hex_34.Thm_GlobalTheory_LevelOneIdeal_val_famMult_one
import Theorems.hex_ef.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_secScal_sval
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_09.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tr_pr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PsiCompare
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R]
namespace GlobalTheory.PsiCompare
theorem _root_.solution (hG : GlobalFnsSt) {D : DegPre R} (hB : D.TauBimult) (E : Fam D (FractionRing R) 1)
    (g : ∀ α : D.X, D.SecB 1 α)
    (hg : ∀ α, GeneratorPullback.SecScal D.P.L (DegPre.famφ D (FractionRing R) α) (DegPre.famε 1) (E.s α) (D.famφB α)
      (DegPre.famε 1) (g α) (DegPre.prB D (FractionRing R)).left 1) : LevelOneEq D g := by
  rintro mu _ rfl T κ y z J hJ
  suffices H : ∀ β, β = 0 + 1 • mu → sval (g β) y.left z J = sval (g 0) (y * cP D T mu).left z J *
      (val (D.psi mu) (κ.left ≫ jFK (R := R) (FractionRing R)) z J * val D.rig T.hom z J).val from
    H mu (by rw [zero_add, one_smul])
  rintro _ rfl
  let ρ : T ⟶ DegPre.BF D (FractionRing R) := lift κ y
  have ρ₁ : ρ ≫ fst _ _ = κ := lift_fst _ _
  have ρ₂ : ρ ≫ DegPre.prB D (FractionRing R) = y := lift_snd _ _
  obtain ⟨⟨u, hu, hc⟩, hv⟩ := gen_fe (D := D) (F := FractionRing R) hG 1 mu 0
  have vu := hv u hu hc _ ρ z J hJ
  have hrel := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).1 (E.fe mu 0 u hu hc) _ ρ.left z J hJ
  rw [← SectionScalarValuation.secScal_sval (hg _) _ z hJ, ← SectionScalarValuation.secScal_sval (hg _) _ z hJ] at hrel
  have htr : (ρ ≫ DegPre.trF D (FractionRing R) mu) ≫ DegPre.prB D (FractionRing R) = y * cP D T mu := by
    rw [Category.assoc, trF_eq, tr_pr, MonObj.comp_mul, ρ₂, comp_cP, comp_cP]
  have C : IsCub (th D z J) := isCub_cubV D.cub hJ
  have hu1 : uVal D (FractionRing R) 1 0 (cP D _ mu) ρ z J = 1 := by
    rw [uVal, cPoint_zero, cubN]
    simp only [Finset.prod_range_one, pow_zero, _root_.mul_one, C.face, inv_one]
  have v₃ : val D.rigK (κ.left ≫ jFK (R := R) (FractionRing R)) z J = val D.rig T.hom z J := by
    rw [← Over.w κ]
    exact (val_pull hJ _ _ _).trans (congrArg (fun q => val D.rig q z J) (Category.assoc _ _ _))
  rw [hu1, _root_.one_mul, ρ₁, LevelOneIdeal.val_famMult_one hB _ hJ, v₃] at vu
  rw [vu] at hrel
  rw [← htr, ← congrArg (fun q => sval (g (0 + 1 • mu)) q.left z J) ρ₂]
  exact hrel
end GlobalTheory.PsiCompare
