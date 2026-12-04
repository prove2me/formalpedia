-- Prove2me | solution 1 for Formalism.L2.Pj.FrCov.Rl.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:02.121641+00:00
-- url     : https://prove2.me/submissions/c231340d-5d37-44e4-bdb6-e5f118e9c2a4

import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_23.hex_f1.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFrLoc
import Definitions.hex_bf.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_GenBCFrameR
import Definitions.hex_ca.hex_b5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Spread
import Definitions.hex_9e.hex_7b.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrCovA
import Theorems.hex_81.hex_af.Thm_Formalism_L2_Pj_FrCov_comb_uniq
import Theorems.hex_2e.hex_ef.Thm_Formalism_L2_Pj_FrCov_comb_bc
import Theorems.hex_0c.hex_66.Thm_Formalism_L2_Pj_FrCov_pm_ext
import Theorems.hex_a9.hex_bd.Thm_Formalism_L2_Pj_FrCov_exists_pm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_13.hex_9f.Thm_Formalism_L2_Pj_ppx_le_cov
import Theorems.hex_24.hex_db.Thm_Formalism_L2_Pj_spMap_algHom_comp
import Theorems.hex_d4.hex_ff.Thm_Formalism_L2_Pj_spMap_dual_comp
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_f2.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_comp
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_stalkMap
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.FrCov
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l}
  {c : Coeff l}
variable (hS' : Out.SecBaseChangeAnySt) (hT : Out.SecTwistSt) {R T T' : Type} [CommRing R] [Algebra c.F R] [CommRing T]
  [Algebra c.F T] [CommRing T'] [Algebra c.F T']
variable {y : FrPt Xo c R} {a : R →ₐ[c.F] T} {M M' N : Mx Dw T} {t t' r : T} {z z' : FrPt Xo c T} {w : FrPt Xo c T'}
namespace Formalism.L2.Pj.FrCov
namespace Rl
theorem _root_.solution (ψ : T →ₐ[c.F] T') (h : Rl y a M t z) :
    FrMap ψ z w ↔ Rl y (ψ.comp a) (fun τ => (M τ).map ψ) (ψ t) w := by
  obtain ⟨hx, hu, pm, s₁, f₁, v₁⟩ := h
  have cb := fun τ i => comb_bc ψ.toRingHom (hu τ i)
  simp only [← Category.assoc, ← spMap_algHom_comp, ← spMap_dual_comp] at cb
  have val : ∀ q : Gx w.x ⟶ Gx z.x, q ≫ (snd (Over.mk z.x) Xo.univ.t.G).left = (snd (Over.mk w.x) Xo.univ.t.G).left →
      q ≫ (fst (Over.mk z.x) Xo.univ.t.G).left = (fst (Over.mk w.x) Xo.univ.t.G).left ≫ spMap ψ.toRingHom → ∀ i,
      ∀ p ∈ (PPx w.x).U i, gs q p _ (z.s.f i) = cst (fst (Over.mk w.x) Xo.univ.t.G).left p (ψ t) * gs (q ≫ pm) p _ (y.s.f i) :=
    fun q s₂ f₂ i p hp => by
      have m := ppx_le_cov q s₂ i hp
      rw [gs_stalkMap q p _ m, v₁ i _ m, map_mul, cst_stalkMap, f₂, cst_comp, ← gs_comp q pm p _ (ppx_le_cov pm s₁ i m)]; rfl
  constructor
  · rintro ⟨hx₂, hu₂, q, s₂, f₂, v₂⟩
    refine ⟨by rw [hx₂, hx, spMap_algHom_comp, Category.assoc], fun τ i => (hu₂ τ i).symm ▸ cb τ i, q ≫ pm,
      by rw [Category.assoc, s₁, s₂], by rw [Category.assoc, f₁, ← Category.assoc, f₂, Category.assoc, spMap_algHom_comp],
      fun i p hp => ?_⟩
    rw [← val q s₂ f₂ i p hp, ← v₂ i (ppx_le_cov q s₂ i), gs_appLE q _ _ _ (𝟙 _) p hp, Category.id_comp]
  · rintro ⟨hx₂, hu₂, pm₂, s₂, f₂, v₂⟩
    have e : w.x = spMap ψ.toRingHom ≫ z.x := by rw [hx₂, hx, spMap_algHom_comp, Category.assoc]
    obtain ⟨q, s₃, f₃⟩ := exists_pm _ e
    refine ⟨e, fun τ i => comb_uniq (hu₂ τ i) (cb τ i), q, s₃, f₃, fun i h => fn_ext fun p hp => ?_⟩
    rw [gs_appLE q _ _ _ (𝟙 _) p hp, Category.id_comp, val q s₃ f₃ i p hp, v₂ i p hp, show q ≫ pm = pm₂ from pm_ext
      (by rw [Category.assoc, f₁, ← Category.assoc, f₃, f₂, Category.assoc, spMap_algHom_comp]) (by rw [Category.assoc, s₁, s₃, s₂])]
end Rl
end Formalism.L2.Pj.FrCov
