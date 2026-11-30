-- Prove2me | solution 1 for PositivityTheory.Xgn.maximal_torus_in_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:04:04.656154+00:00
-- url     : https://prove2.me/submissions/8b9136e0-19a0-4aeb-8ac5-14a45e83c53a

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_4d.hex_6a.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MaximalTorusInFibre
import Theorems.hex_fa.hex_08.Thm_PositivityTheory_Xgn_MaximalTorusFibre_field_case
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_4e.hex_15.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_toUnit_left__942dca687bf8
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b8.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_Out_GtBCPf_grpT
import Theorems.hex_5e.hex_e7.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_IsGrpPullback_one_left
import Theorems.hex_32.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_grpT
import Theorems.hex_87.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_isMonHom_of_grpPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory.Xgn.MaximalTorusFibre GlobalTheory.TorusToProper ReciprocityTheory.ChartRestriction.G.Out.GtBCPf ReciprocityTheory.ChartRestriction.G.Out.PullGtPf
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (X : Type) [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (u : splitTorus S X ⟶ G) [IsMonHom u] (k : Type) [Field k] (x : Sp k ⟶ S), (∀ (A : Type) [CommRing A] (g : k →+* A) (t : Over.mk (spMap g ≫ x) ⟶ splitTorus S X), t ≫ u = 1 → t = 1) → ∀ (Gk : Over (Sp k)) [GrpObj Gk] (ψ : Gk.left ⟶ G.left), IsGrpPullback Gk G x ψ → ∀ τ : TorusExtension Gk, (letI := τ.addCommGroup; Module.finrank ℤ τ.X ≤ Module.finrank ℤ X) → letI := τ.grpB; ∀ (A : Type) [CommRing A] (g : k →+* A) (p : Over.mk (spMap g) ⟶ Gk), p ≫ τ.q = 1 ↔ ∃ t : Over.mk (spMap g ≫ x) ⟶ splitTorus S X, (t ≫ u).left = p.left ≫ ψ := by
  intro S G _ X _ _ _ u _ k _ x hu Gk _ ψ hψ τ hr A _ g p
  letI : Algebra k A := g.toAlgebra
  have one_left : ∀ {T : Scheme.{0}} (Z M : Over T) [GrpObj M],
      (1 : Z ⟶ M).left = Z.hom ≫ (η : 𝟙_ (Over T) ⟶ M).left := by
    intro T Z M _
    show (toUnit Z ≫ η).left = _
    rw [Over.comp_left, toUnit_left']
  have gT := grpT x X
  have hTsnd := hT_snd x X
  have hcond : (hT x X ≫ u.left) ≫ G.hom = (splitTorus (Sp k) X).hom ≫ x := by
    rw [Category.assoc, Over.w u, hTsnd]
  let v : splitTorus (Sp k) X ⟶ Gk :=
    Over.homMk (hψ.1.lift (hT x X ≫ u.left) (splitTorus (Sp k) X).hom hcond) (hψ.1.lift_snd _ _ _)
  have hvψ : v.left ≫ ψ = hT x X ≫ u.left := hψ.1.lift_fst _ _ _
  haveI : IsMonHom v := isMonHom_of_grpPullback gT hψ u v hvψ
  have toS : ∀ (B : Type) [CommRing B] [Algebra k B] (t' : sp k B ⟶ splitTorus (Sp k) X),
      (t'.left ≫ hT x X) ≫ (splitTorus S X).hom =
        (Over.mk (spMap (algebraMap k B) ≫ x)).hom := by
    intro B _ _ t'
    rw [Category.assoc, hTsnd, ← Category.assoc, Over.w t']
    rfl
  have hv : ∀ (B : Type) [CommRing B] [Algebra k B] (t' : sp k B ⟶ splitTorus (Sp k) X),
      t' ≫ v = 1 → t' = 1 := by
    intro B _ _ t' ht'
    let t : Over.mk (spMap (algebraMap k B) ≫ x) ⟶ splitTorus S X :=
      Over.homMk (t'.left ≫ hT x X) (toS B t')
    have ht1 : t ≫ u = 1 := by
      ext1
      rw [Over.comp_left, one_left]
      show (t'.left ≫ hT x X) ≫ u.left = _
      rw [Category.assoc, ← hvψ, ← Category.assoc, ← Over.comp_left, ht', one_left,
        Category.assoc, IsGrpPullback.one_left hψ]
      simp only [Over.mk_hom, Category.assoc]
    have ht := hu B (algebraMap k B) t ht1
    ext1
    apply gT.1.hom_ext
    · have h2 := congrArg (fun s => Over.Hom.left s) ht
      rw [show t'.left ≫ hT x X = t.left from rfl, h2, one_left, one_left, Category.assoc,
        IsGrpPullback.one_left gT]
      simp only [Over.mk_hom, Category.assoc]
    · rw [Over.w t', Over.w (1 : sp k B ⟶ splitTorus (Sp k) X)]
  have key := field_case (K := k) v hv τ hr A p
  rw [key]
  constructor
  · rintro ⟨t', rfl⟩
    refine ⟨Over.homMk (t'.left ≫ hT x X) (toS A t'), ?_⟩
    rw [Over.comp_left, Over.comp_left]
    show (t'.left ≫ hT x X) ≫ u.left = (t'.left ≫ v.left) ≫ ψ
    rw [Category.assoc, Category.assoc, hvψ]
  · rintro ⟨t, ht⟩
    let L := gT.1.lift t.left (spMap g) (Over.w t)
    have hL1 : L ≫ hT x X = t.left := gT.1.lift_fst _ _ _
    have hL2 : L ≫ (splitTorus (Sp k) X).hom = spMap g := gT.1.lift_snd _ _ _
    refine ⟨Over.homMk L hL2, ?_⟩
    ext1
    apply hψ.1.hom_ext
    · show (L ≫ v.left) ≫ ψ = p.left ≫ ψ
      rw [Category.assoc, hvψ, ← Category.assoc, hL1, ← Over.comp_left, ht]
    · show (L ≫ v.left) ≫ Gk.hom = p.left ≫ Gk.hom
      rw [Category.assoc, Over.w v, hL2]
      exact (Over.w p).symm
end PositivityTheory.Xgn
