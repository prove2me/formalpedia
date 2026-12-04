-- Prove2me | solution 1 for GlobalTheory.ZH.GradedCharts.hasCharts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:51:58.026662+00:00
-- url     : https://prove2.me/submissions/d649ec02-bcc4-4d71-8ab4-3cdd41137f94

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_e9.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisAdaptedToIdempotents
import Definitions.hex_28.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisLatticeNear
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnitCharts
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_ae.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedTestDimensionsAndSplitFibre
import Definitions.hex_a6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNeZeroOfLe
import Definitions.hex_31.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LePreimageOpenPartIffTestCoordinates
import Definitions.hex_97.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomGenericPoint
import Definitions.hex_3e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanRowsClassZeroEqInvariantStatement
import Definitions.hex_fc.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeometricTestMapClassicalPointStatement
import Definitions.hex_7d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsoSpecialFibreTestGeometricTestStatement
import Definitions.hex_78.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedChartsStatement
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_ce.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LeOfClosedPoints
import Definitions.hex_22.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HasGradedChartsNearGenericPointClosure
import Theorems.hex_bb.hex_57.Thm_GlobalTheory_ZH_GradedCharts_split_geoTest
import Theorems.hex_f9.hex_50.Thm_GlobalTheory_T_exists_geometricTest_map_classicalPoint
import Theorems.hex_f6.hex_60.Thm_GlobalTheory_T_exists_iso_special_fibre_test_geometric_test
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_cd.hex_86.Thm_GlobalTheory_ZH_FreeNear_finite_char
import Theorems.hex_a2.hex_df.Thm_GlobalTheory_ZH_GradedCharts_cl_of_test
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_ZH_GradedCharts_exists_adapted
import Theorems.hex_33.hex_58.Thm_GlobalTheory_ZH_GradedCharts_exists_immersion
import Theorems.hex_9f.hex_11.Thm_GlobalTheory_ZH_GradedCharts_exists_sections
import Theorems.hex_95.hex_aa.Thm_GlobalTheory_ZH_GradedCharts_split_pull_of_comp
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_ZH_RatModel_Div_of_specializes
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GradedCharts
open GlobalTheory.ProjSpace GlobalTheory.ZJ Matrix
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real} {M : RatModel o Ω}
  {U₀ : M.Z.Opens} {EE : M.Lat S.J}
namespace GlobalTheory.ZH.GradedCharts
theorem _root_.solution : GlobalTheory.UT.LL → ∀ (o Ω : Type) [CommRing o] [Field Ω] [Algebra o Ω] [ArithBase o Ω] (S : ThetaSys o Ω) (ρ : S.Real) (M : RatModel o Ω) (U₀ : M.Z.Opens) (EE : M.Lat S.J), BaseFacts S M U₀ EE → ∀ (Q : Clos ρ M U₀ EE) (ex : Q.Ext), S.Big → ρ.HasGeo → ex.core.Fib → ex.core.HasCharts := by
  intro hL o Ω _ _ _ hA S ρ M U₀ EE hB Q ex hBig hGeo hFib z
  change M.Z at z
  obtain ⟨W, l, A, A', wt, hW, hz, hle, hsup, hO, hAA, hwt⟩ := exists_adapted hB Q z
  obtain ⟨R, _, _, t, ht, htz, htW⟩ := exists_immersion hW hz
  have hT : ∀ q, S.TT M z = S.TT M (t q) := fun q => by
    have h1 : z ⤳ t q := htz ▸ ((PrimeSpectrum.le_iff_specializes ⊥ q).1 bot_le).map t.continuous
    have h2 : S.supI M z = S.supI M (t q) :=
      (hsup _ (htW (Set.mem_univ q))).antisymm fun a ha => RatModel.Div.of_specializes ha h1
    exact congrArg (fun I => S.perp (AddSubgroup.closure I)) h2
  obtain ⟨H, s, haff, hcov, hcrd⟩ := exists_sections hB Q hAA hwt ⟨z, hz⟩ hle hO t htW hT
  have := FreeNear.finite_char S (S.TT M z)
  refine ⟨R, inferInstance, inferInstance, t, ht, htz, ofSec wt 0 s haff hcov, fun p _ y τ x hx h hh h1 h2 => ?_⟩
  have hU := cl_of_test τ
  obtain ⟨y₀, g, c, ⟨tm⟩⟩ := (GlobalTheory.T.exists_geometricTest_map_classicalPoint hL o Ω S ρ M U₀ EE hB Q hBig hGeo).1 p y hU
  obtain ⟨e, he, hef⟩ := GlobalTheory.T.exists_iso_special_fibre_test_geometric_test hL o Ω S ρ M U₀ EE hB Q ex p y y₀ g c tm τ hBig hFib
  have hy : t (x (IsLocalRing.closedPoint _)) = y (ZH.cPt p) :=
    (congrArg (fun f => f (IsLocalRing.closedPoint (ZH.kb p))) hx).trans
      (congrArg y (IsLocalRing.comap_closedPoint (IsLocalRing.residue (ZH.OO p))))
  have hyW := (congrArg (· ∈ W) hy).mp (htW (Set.mem_univ _))
  have : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget _).map e.inv))
  have hei : e.inv.left ≫ e.hom.left = 𝟙 _ := by rw [← Over.comp_left, e.inv_hom_id, Over.id_left]
  have hie : e.hom.left ≫ e.inv.left = 𝟙 _ := by rw [← Over.comp_left, e.hom_inv_id, Over.id_left]
  obtain ⟨h', hh'⟩ : ∃ h' : ((Over.pullback (ZJ.rPt p ≫ spMap τ.j)).obj τ.H).left ⟶
    pullback (Q.G.ι ≫ Q.P.hom) t, h' = h := ⟨h, rfl⟩
  subst hh'
  have : IsAffineHom h' := hh
  have hφ1 : (e.inv.left ≫ h') ≫ pullback.fst _ _ ≫ Q.G.ι = g.mod.r ≫ tm.f ≫ (Q.P.hom ⁻¹ᵁ Q.W tm.l).ι := by
    have h3 : h' ≫ pullback.fst (Q.G.ι ≫ Q.P.hom) t ≫ Q.G.ι =
        e.hom.left ≫ g.mod.r ≫ tm.f ≫ (Q.P.hom ⁻¹ᵁ Q.W tm.l).ι :=
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Q.G.ι) h1).trans (Category.assoc _ _ _))).trans hef.symm
    rw [Category.assoc, h3, reassoc_of% hei]
  have hφ2 : (e.inv.left ≫ h') ≫ pullback.snd _ _ ≫ t = g.mod.Φ.G.hom ≫ ZH.rPt p ≫ y := by
    have h3 : h' ≫ pullback.snd (Q.G.ι ≫ Q.P.hom) t ≫ t =
        ((Over.pullback (ZJ.rPt p ≫ spMap τ.j)).obj τ.H).hom ≫ ZH.rPt p ≫ y :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) h2).trans ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) hx)))
    rw [Category.assoc, h3]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ ZH.rPt p ≫ y) (Over.w e.inv))
  obtain ⟨d, hd, cc, hs⟩ := split_geoTest hL hB Q hBig hAA hwt _ _ haff hcov hcrd g c tm hU (hle hyW)
    ((hT _).trans (congrArg (S.TT M) hy)) (hO _ hyW) (e.inv.left ≫ h') hφ1 hφ2
  exact ⟨d, hd, cc, split_pull_of_comp e _ h' _ (by rw [reassoc_of% hie]) hs⟩
end GlobalTheory.ZH.GradedCharts
