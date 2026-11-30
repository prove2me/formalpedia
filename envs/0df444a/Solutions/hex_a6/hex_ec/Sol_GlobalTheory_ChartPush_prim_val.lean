-- Prove2me | solution 1 for GlobalTheory.ChartPush.prim_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:26:59.371125+00:00
-- url     : https://prove2.me/submissions/e0117d30-6f97-48e8-96ac-5c7fca3da7be

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_83.hex_d9.Thm_GlobalTheory_ChartPush_exists_down_om
import Theorems.hex_7a.hex_b9.Thm_GlobalTheory_ChartPush_lam_one_left
import Theorems.hex_cf.hex_19.Thm_GlobalTheory_ChartPush_prod_lam
import Theorems.hex_5e.hex_d0.Thm_P2M_GlobalTheory_ChartPush_c__push_863c38f6fba1
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_ChartPush_rig_val
import Theorems.hex_4a.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_eta_one
import Theorems.hex_d1.hex_e3.Thm_P2M_GlobalTheory_DegPull_exists_good__8835be56d0ec
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_fb.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gen_unique
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
variable {Z : Scheme.{0}} {z : Z} {J : (Z ⟶ t.G.left) → t.PP.L.ι} {J' : (Z ⟶ t'.G.left) → t'.PP.L.ι}
  (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J')
include hJ hJ'
namespace GlobalTheory.ChartPush
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen)
    (hr : LB.Gen.Maps (LB.linCombIso w (K := PUnit.{1}) (fun _ => eSec t'.G) (fun _ => 1)) t'.PP.rig
      (ν.cm.rigPull t.PP.L t.PP.rig)) {wP : PrimTyG t} {wP' : PrimTyG t'} (hP : IsPrimG t wP) (hP' : IsPrimG t' wP')
    {T : Over X'} (x : T ⟶ t'.G) (r : Z ⟶ T.left) :
    val wP ((r ≫ x.left) ≫ ν.φ) z J = om w z J J' (r ≫ x.left) *
      (lam (fun p : T ⟶ t'.G => om w z J J' (r ≫ p.left)) x (x ≫ t'.act.act H.w0))⁻¹ * val wP' (r ≫ x.left) z J' := by
  have i₀ : (𝟙 t'.G : t'.G ⟶ t'.G).left ≫ ν.φ = ν.φ ≫ (𝟙 t.G : t.G ⟶ t.G).left := by simp
  obtain ⟨u, hu, vu⟩ := exists_down_om hw t.PP.isLB t'.PP.isLB
    (φ' := Sum.elim (fun _ : Fin 1 => 𝟙 t'.G.left) (cφG t' ![𝟙 t'.G, t'.act.act H.w0])) ν.φ (by
      rintro (k | I)
      · simp
      · exact cφ_push ν ν.φ i₀ (ν.act _) I) wP hP.1
  have wt : ∀ {T : Over X'} (x : T ⟶ t'.G) {U : Type} [CommGroup U] (h : (T.left ⟶ t'.G.left) → U),
      ∏ k, h (x.left ≫ Sum.elim (fun _ : Fin 1 => 𝟙 t'.G.left) (cφG t' ![𝟙 t'.G, t'.act.act H.w0]) k) ^
        (Sum.elim (fun _ => 1) (fun I => -cε 2 I) k : ℤ) =
        h x.left * (lam (fun p : T ⟶ t'.G => h p.left) x (x ≫ t'.act.act H.w0))⁻¹ := fun x U _ h =>
    DVR.prod_sum₂ _ (by simp) (DVR.prod_neg _ _ ((prod_lam x _ _ h).trans (by rw [Category.comp_id])))
  have key := gen_unique t'.PP.isLB t'.G.hom (eSec t'.G) (Over.w η[t'.G]) (hG _ _ hA).2 hu hP'.1 (fun y I' hI' => by
    obtain ⟨I, hI⟩ := DegPull.exists_good' t.PP.isLB y
    have a := vu _ (eSec t'.G) y I I' hI hI'
    have b := wt η[t'.G] (om w y I I')
    rw [GermB.eta_one, lam_one_left, inv_one, _root_.mul_one, ← GermB.eta_one] at b
    have c := rig_val hI hI' hr (𝟙 X')
    have d := (val_pull hI _ _ _).symm.trans (val_corr hI hP.2 (𝟙 X' ≫ ρ))
    have d' := (val_pull hI' _ _ _).symm.trans (val_corr hI' hP'.2 (𝟙 X'))
    have e : eSec t'.G ≫ ν.φ = (𝟙 X' ≫ ρ) ≫ eSec t.G := by
      rw [Category.id_comp]; exact ν.cm.e_comm.trans (congrArg (· ≫ eSec t.G) ν.base)
    rw [e] at a
    rw [Category.id_comp] at d'
    have f := a.symm.trans (d.trans c)
    rw [Category.id_comp] at f
    exact (mul_left_cancel ((congrArg₂ (· * ·) b.symm rfl).trans f)).trans d'.symm) _ (r ≫ x.left) z J' hJ'
  refine (vu _ _ z J J' hJ hJ').trans (congrArg₂ (· * ·) ?_ key)
  refine Eq.trans (Finset.prod_congr rfl fun I _ => ?_) (wt x (fun q => om w z J J' (r ≫ q)))
  rw [Category.assoc r]
end GlobalTheory.ChartPush
