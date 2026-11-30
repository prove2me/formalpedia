-- Prove2me | solution 1 for GlobalTheory.FrameCompare.rigid_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:34:22.388623+00:00
-- url     : https://prove2.me/submissions/6798ac94-af85-4f08-b268-87663c358ead

import Mathlib
import Definitions.hex_4d.hex_58.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_SymmetricAdjointUnits
import Definitions.hex_4c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameBiextDictionarySecondPartialLaw
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecondCubicalLawIffClause
import Theorems.hex_0c.hex_39.Thm_GlobalTheory_FrameCompare_exists_rigid
import Theorems.hex_a4.hex_f9.Thm_GlobalTheory_FrameCompare_pp_zero
import Theorems.hex_ee.hex_ec.Thm_GlobalTheory_FrameCompare_ad_axes_val
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_FrameBiextId_PP_gen
import Theorems.hex_6f.hex_59.Thm_GlobalTheory_FrameBiextId_VV_ext
import Theorems.hex_7b.hex_ba.Thm_GlobalTheory_FrameBiextId_VV_one
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_e4.hex_31.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtTwoPoints_eq_ev
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ad.hex_fd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_ros
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.IndefiniteRowSideFullHecke.RigidAdjointFrameLaws
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD GlobalTheory.FrameBiextId
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt FGLaw)
open MvPolynomial (X)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S : Type} [CommRing S] (x0 : Sp S ⟶ X0) {d : ℕ}

variable {t x0} {j : JetPts t.G x0 d} (e : FrameFam t.G x0 t.PP.L j)
variable (t)
variable {t} {x : ∀ m, jOG x0 d m 1 ⟶ t.G} {e' : ∀ m, FrTyG t x0 d x m} {G : FGLaw S d} {A : Germ.OAct (𝓞 E) G}
  (hz : ∀ m, homAt x0 (jetAug : Jet S (Fin 1 × Fin d) m →ₐ[S] S) ≫ x m = 1)
include hz
namespace GlobalTheory.FrameCompare
theorem _root_.solution (hax : FrAxes t x0 d x e') (a : 𝓞 E) (ad : PS S 2 d) :
    (∃ wL : AdTy t a, (wL.IsGen ∧ AdRigid t a wL) ∧ AdClause t x0 d x e' A.act a wL ad) ↔
      (∃ wL : AdTy t a, wL.IsGen ∧ AdClause t x0 d x e' A.act a wL ad) ∧
        ev (n := 1) ![0, pt S d 0] ad = 1 ∧ ev (n := 1) ![pt S d 0, 0] ad = 1 := by
  have hL := t.PP.isLB
  constructor
  · rintro ⟨wL, ⟨hw, hr⟩, h⟩
    refine ⟨⟨wL, hw, h⟩, (formalSeriesValueAtTwoPoints_eq_ev ad 0 (gen 0)).symm.trans (VV_ext (x0 := x0) hL fun m y J hJ => ?_),
      (formalSeriesValueAtTwoPoints_eq_ev ad (gen 0) 0).symm.trans (VV_ext (x0 := x0) hL fun m y J hJ => ?_)⟩
    · have k := (val_ros wL (PP m x (gen 0)) hJ _ _).symm.trans ((val_corr hJ hr.2 _).trans (val_one _))
      rw [MonObj.comp_one, Category.comp_id] at k
      rw [(ad_axes_val hz hax h hJ _).2, k, VV_one, Units.val_one]
    · have k := (val_ros wL (PP m x (gen 0)) hJ _ _).symm.trans ((val_corr hJ hr.1 _).trans (val_one _))
      rw [MonObj.comp_one, Category.comp_id] at k
      rw [(ad_axes_val hz hax h hJ _).1, k, VV_one, Units.val_one]
  · rintro ⟨⟨wL, hw, h⟩, h0, h1⟩
    obtain ⟨w', hw', hv⟩ := exists_rigid t a wL hw
    refine ⟨w', hw', fun m => (h m).imp fun U hU => ⟨hU.1, corr_of_val hL fun y J hJ => ?_⟩⟩
    have z0 : ∀ u : Q S d 2, val₂ wL y J 1 (PP m x u) = 1 := fun u => Units.ext (by
      have k := congrArg (sb ![u]) ((formalSeriesValueAtTwoPoints_eq_ev ad 0 (gen 0)).trans h0)
      rw [formalPointSubstitutionSeries_valueAtTwoPoints, map_zero, sq_gen, map_one] at k
      exact (ad_axes_val hz hax h hJ u).2.symm.trans ((congrArg (VV m y) k).trans (VV_one m y)))
    have z1 : ∀ u : Q S d 2, val₂ wL y J (PP m x u) 1 = 1 := fun u => Units.ext (by
      have k := congrArg (sb ![u]) ((formalSeriesValueAtTwoPoints_eq_ev ad (gen 0) 0).trans h1)
      rw [formalPointSubstitutionSeries_valueAtTwoPoints, map_zero, sq_gen, map_one] at k
      exact (ad_axes_val hz hax h hJ u).1.symm.trans ((congrArg (VV m y) k).trans (VV_one m y)))
    have z2 := z0 0
    rw [pp_zero hz] at z2
    refine Eq.trans ((val_mul hJ _ _ _).trans (Eq.trans (congrArg₂ (· * ·) ?_ rfl) (val_mul hJ _ _ _).symm))
      (val_corr hJ hU.2 _)
    refine (val_ros w' (𝟙 (jOG x0 d m 2)) hJ _ _).trans (Eq.trans ?_ (val_ros wL (𝟙 (jOG x0 d m 2)) hJ _ _).symm)
    rw [Category.id_comp, Category.id_comp, hv _ _ y J hJ, PP_gen, PP_gen, z0, z1, z2]
    simp
end GlobalTheory.FrameCompare
