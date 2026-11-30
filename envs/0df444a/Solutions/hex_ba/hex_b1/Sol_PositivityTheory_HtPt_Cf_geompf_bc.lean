-- Prove2me | solution 1 for PositivityTheory.HtPt.Cf.geompf_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:51:08.555273+00:00
-- url     : https://prove2.me/submissions/8223b33f-e1af-4f63-99fc-d89c41d10c05

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_fe.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_BaseChangeKernels_IBIsKernel
import Definitions.hex_5c.hex_c0.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_LbIsoPullPull
import Theorems.hex_80.hex_d0.Thm_PositivityTheory_HtPt_Cf_lbIso_pull_pull
import Theorems.hex_a7.hex_46.Thm_PositivityTheory_HtPt_Cf_pf_pull
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cf
namespace PositivityTheory.HtPt.Cf
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0), (∀ (k k₂ : Type) [Field k] [Field k₂] (f : k →+* k₂) (x : Sp k ⟶ X0), GeomPF t x → GeomPF t (spMap f ≫ x)) ∧ ∀ (X₂ : Scheme.{0}) (t₂ : SAB H X₂) (f : X₂ ⟶ X0) (_ : SABMap t₂ t f) (k : Type) [Field k] (x : Sp k ⟶ X₂), GeomPF t₂ x ↔ GeomPF t (x ≫ f) := by
  intro E _ _ _ H X0 t
  have hL := t.PP.isLB
  refine ⟨fun k k₂ _ _ f x h => ?_, fun X₂ t₂ f m k _ x => ?_⟩
  · let φ : pullback t.G.hom (spMap f ≫ x) ⟶ pullback t.G.hom x :=
      pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap f) (by rw [Category.assoc, pullback.condition])
    have e : φ ≫ pullback.fst t.G.hom x = pullback.fst _ _ := pullback.lift_fst _ _ _
    have hg : IsGrpPullback ((Over.pullback (spMap f ≫ x)).obj t.G) ((Over.pullback x).obj t.G) (spMap f) φ :=
      (isGrpPullback_pullback t.G x).cancel ((isGrpPullback_pullback t.G _).congr rfl e.symm) (pullback.lift_snd _ _ _)
    exact pf_pull (spMap f) hg (pull_isLB hL _) (pull_isLB hL _) (lbIso_pull_pull hL _ φ _ e) h
  · have hL₂ := t₂.PP.isLB
    have h₁ := (isGrpPullback_pullback t₂.G x).comp m.cart
    have h₂ := isGrpPullback_pullback t.G (x ≫ f)
    obtain ⟨w, hw, -⟩ := m.lin
    have w₁ : LBIso (t₂.PP.L.pull (pullback.fst t₂.G.hom x)) ((t.PP.L.pull m.cm.F).pull (pullback.fst t₂.G.hom x)) :=
      LBIso.chartPull (chartPullPull _ _ _ rfl) (chartPullPull _ _ _ rfl) ⟨w, hw⟩
    have w₂ := LBIso.trans (pull_isLB hL₂ _) (pull_isLB (pull_isLB hL _) _) (pull_isLB hL _) w₁
      (lbIso_pull_pull hL m.cm.F (pullback.fst t₂.G.hom x) _ rfl).symm
    constructor
    · intro h
      obtain ⟨e, he, hφ⟩ := grpPullback_iso h₂ h₁
      refine pf_pull (𝟙 _) (isGrpPullback_of_iso e) (pull_isLB hL₂ _) (pull_isLB hL _) ?_ h
      refine LBIso.trans (pull_isLB hL _) (pull_isLB (pull_isLB hL _) _) (pull_isLB (pull_isLB hL₂ _) _)
        (lbIso_pull_pull hL _ e.hom.left _ hφ) ?_
      exact LBIso.chartPull (chartPullPull _ _ _ rfl) (chartPullPull _ _ _ rfl) w₂.symm
    · intro h
      obtain ⟨e, he, hφ⟩ := grpPullback_iso h₁ h₂
      refine pf_pull (𝟙 _) (isGrpPullback_of_iso e) (pull_isLB hL _) (pull_isLB hL₂ _) ?_ h
      exact LBIso.trans (pull_isLB hL₂ _) (pull_isLB hL _) (pull_isLB (pull_isLB hL _) _) w₂
        (lbIso_pull_pull hL _ e.hom.left _ hφ)
end PositivityTheory.HtPt.Cf
