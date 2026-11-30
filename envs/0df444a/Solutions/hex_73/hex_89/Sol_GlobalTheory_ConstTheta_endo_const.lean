-- Prove2me | solution 1 for GlobalTheory.ConstTheta.endo_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:42.360159+00:00
-- url     : https://prove2.me/submissions/68f34003-6595-42dc-9040-80f20a574d7d

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_0a.hex_05.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SubsingletonSpDualNumber
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_11.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FormallyUnramifiedMulInvertibleInteger
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenInfOfIsSeparated
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfSmallExtension
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
import Theorems.hex_4e.hex_ee.Thm_GlobalTheory_ConstTheta_rigidity
import Theorems.hex_8c.hex_20.Thm_GlobalTheory_PolBaseChange_eSec_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ConstTheta
open GlobalTheory.CechPic
variable {K : Type} [Field K]
variable {A : Over (Sp (DualNumber K))} {A₀ : Over (Sp K)} [GrpObj A] [GrpObj A₀] {io : A₀.left ⟶ A.left}
  {ψ : A.left ⟶ A₀.left}
namespace GlobalTheory.ConstTheta
theorem _root_.solution (hG : Out.GlobalFnsSt) (hA : IsAbelianScheme A)
    (hi : IsGrpPullback A₀ A (spMap (TrivSqZeroExt.fstHom K K K).toRingHom) io)
    (hψ : IsGrpPullback A A₀ (spMap (algebraMap K (DualNumber K))) ψ) (e : io ≫ ψ = 𝟙 _)
    (f : A ⟶ A) (f₀ : A₀ ⟶ A₀) [IsMonHom f] [IsMonHom f₀] (h : f₀.left ≫ io = io ≫ f.left) :
    f.left ≫ ψ = ψ ≫ f₀.left := by
  have w : (ψ ≫ f₀.left) ≫ A₀.hom = A.hom ≫ spMap (algebraMap K (DualNumber K)) := by
    rw [Category.assoc, Over.w, hψ.1.w]
  let b : A ⟶ A := Over.homMk (hψ.1.lift (ψ ≫ f₀.left) A.hom w) (hψ.1.lift_snd _ _ _)
  have hb : b.left ≫ ψ = ψ ≫ f₀.left := hψ.1.lift_fst _ _ _
  suffices H : f = b by rw [H, hb]
  refine rigidity hG hA hi.1 (hψ.1.hom_ext ?_ ?_) (Over.OverMorphism.ext (hψ.1.hom_ext ?_ ?_))
  · rw [← h, Category.assoc, Category.assoc, hb, e, reassoc_of% e, Category.comp_id]
  · rw [Category.assoc, Category.assoc, Over.w, Over.w]
  · have h₁ : eSec A ≫ ψ = _ ≫ eSec A₀ := PolBaseChange.eSec_comm hψ
    have h₂ : eSec A₀ ≫ f₀.left = eSec A₀ := congrArg (fun z => z.left) (IsMonHom.one_hom f₀)
    rw [IsMonHom.one_hom f]
    change eSec A ≫ ψ = (eSec A ≫ b.left) ≫ ψ
    rw [Category.assoc, hb, reassoc_of% h₁, h₂, h₁]
  · rw [Over.w, Over.w]
end GlobalTheory.ConstTheta
