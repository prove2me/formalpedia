-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AbB.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:21:22.165542+00:00
-- url     : https://prove2.me/submissions/9ad61c8c-3039-445d-ab73-2ac1f88ef594

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_34.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SplitTorusToAbelianVarietyConst
import Definitions.hex_e7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfLamEq
import Definitions.hex_b4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGroupQuotientPullback
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_47.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsStalkHom
import Definitions.hex_7f.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PicardClassTrivialBySeesaw
import Definitions.hex_b9.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionAbelianQuotient
import Theorems.hex_48.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_AbB_pic_inj_field
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CechPic
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AbB
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.PackageDescent GlobalTheory.BiextTriv GlobalTheory.GeneratorLaw GlobalTheory.TorusUnit GlobalTheory.CompanionTheory.TorusPic
attribute [local instance] Over.cartesianMonoidalCategory
variable {k : Type} [Field k]
namespace GlobalTheory.CompanionTheory.Ar.AbB
theorem _root_.solution {G : Over (Sp k)} [GrpObj G] [IsCommMonObj G] (hG : IsSemiAbelian G) (T : TorusExtension G)
    (Y : Over (Sp k)) (hs : Smooth Y.hom) (hc : GeometricallyConnected Y.hom) (y₀ : 𝟙_ (Over (Sp k)) ⟶ Y)
    (F : ∀ {Z : Over (Sp k)}, (Z ⟶ T.B) → (Z ⟶ Y) → Pic Z.left)
    (nat : ∀ {Z Z' : Over (Sp k)} (h : Z' ⟶ Z) (x : Z ⟶ T.B) (y : Z ⟶ Y), pull h.left (F x y) = F (h ≫ x) (h ≫ y))
    (hq : ∀ {Z : Over (Sp k)} (u : Z ⟶ G) (y : Z ⟶ Y), F (u ≫ T.q) y = 0)
    (h1 : ∀ {Z : Over (Sp k)} (x : Z ⟶ T.B), F x (toUnit Z ≫ y₀) = 0)
    {Z : Over (Sp k)} (x : Z ⟶ T.B) (y : Z ⟶ Y) : F x y = 0 := by
  have c : F (fst T.B Y) (snd T.B Y) = 0 := by
    refine pic_inj_field k G hG T Y hs hc y₀ _ ?_ ?_
    · rw [nat, lift_fst, lift_snd]
      exact hq _ _
    · rw [nat, lift_fst, lift_snd]
      exact h1 _
  have h := congrArg (pull (lift x y).left) c
  rwa [nat, map_zero, lift_fst, lift_snd] at h
end GlobalTheory.CompanionTheory.Ar.AbB
