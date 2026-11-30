-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.linQ_eq_diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:55.93223+00:00
-- url     : https://prove2.me/submissions/7ba9060d-a2ef-4963-ad40-159ec9115057

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_89.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianQuotientDifferentialMatrix
import Theorems.hex_e8.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lin_comb_tanPt
import Theorems.hex_f8.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lin_tanPt_isTan
import Theorems.hex_5c.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_Lin_germ_tg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_13.hex_77.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_tanV_comp_jetMap
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_ad.hex_fc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_chart
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_11.hex_54.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_LinEig_coeff_psTrunc__c43d8a44e842
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open Formalism.MainNotions.ModuliIntegralCharts.H1.LinEig
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Lin
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) [StarRing (𝓞 E)]
    (_hstar : ∀ a : 𝓞 E, star a = H.bar a) (X : Scheme.{0}) (t : SAB H X) (k : Type) [Field k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] (x : Sp k ⟶ X) (Q : AbQuot t x) (d d' : ℕ) (g : GermAt t x d)
    (gB : GermAt Q.tB (𝟙 (Sp k)) d') (P : Matrix (Fin d') (Fin d) k) (hP : Q.IsDiff g gB P)
    (Qs : Fin d' → PS k 1 d) (_hQ0 : ∀ i, MvPowerSeries.constantCoeff (Qs i) = 0)
    (hQ : ∀ m, fibPt t x (g.x m) ≫ Q.q = homAt (𝟙 (Sp k)) (sub1 Qs m) ≫ gB.x m) : linQ Qs = P := by
  classical
  ext i l
  suffices h : (fun i => linQ Qs i l) = fun i => P i l from congrFun h i
  let τ : Jet k (Fin 1 × Fin d) (0 + 1) →ₐ[k] DualNumber k :=
    tanV (fun p : Fin 1 × Fin d => (Pi.single l 1 : Fin d → k) p.2)
  let v : Sp (DualNumber k) ⟶ ((Over.pullback x).obj t.G).left :=
    pullback.lift (g.tg l) (spMap (algebraMap k (DualNumber k))) (g.tan l).1
  have hv1 : v ≫ pullback.fst t.G.hom x = g.tg l := pullback.lift_fst _ _ _
  have hv2 : v ≫ ((Over.pullback x).obj t.G).hom = spMap (algebraMap k (DualNumber k)) :=
    pullback.lift_snd _ _ _
  have hdiff := hP l v hv1 hv2
  have hvF : v = spMap (τ : Jet k (Fin 1 × Fin d) (0 + 1) →+* DualNumber k) ≫ (fibPt t x (g.x 1)).left := by
    apply pullback.hom_ext
    · rw [hv1, germ_tg g l, Category.assoc]
      have : (fibPt t x (g.x 1)).left ≫ pullback.fst t.G.hom x = (g.x 1).left := pullback.lift_fst _ _ _
      rw [this]
      rfl
    · refine hv2.trans ?_
      rw [Category.assoc]
      have : (fibPt t x (g.x 1)).left ≫ pullback.snd t.G.hom x =
          spMap (algebraMap k (Jet k (Fin 1 × Fin d) 1)) ≫ 𝟙 _ := pullback.lift_snd _ _ _
      rw [this, Category.comp_id]
      exact (spMap_comp_alg τ).symm
  have hsub : τ.comp (sub1 Qs 1 : Jet k (Fin 1 × Fin d') 1 →ₐ[k] Jet k (Fin 1 × Fin d) 1) =
      tanV (fun p : Fin 1 × Fin d' => linQ Qs p.2 l) := by
    show (tanV (fun p : Fin 1 × Fin d => (Pi.single l 1 : Fin d → k) p.2) :
        Jet k (Fin 1 × Fin d) (0 + 1) →ₐ[k] DualNumber k).comp
      (jetMap (fun q : Fin 1 × Fin d' => psTrunc 1 (Qs q.2) -
        MvPolynomial.C (MvPolynomial.constantCoeff (psTrunc 1 (Qs q.2)))) fun _ => sub_const_mem_orig _) = _
    rw [tanV_comp_jetMap]
    congr 1
    funext q
    rw [Finset.sum_eq_single ((0 : Fin 1), l)]
    · rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm,
        sub_zero, coeff_psTrunc' 1 _ _ (by simp)]
      simp [linQ]
    · rintro ⟨a, b⟩ _ hb
      have hbl : b ≠ l := by
        intro h
        apply hb
        rw [h, Subsingleton.elim a 0]
      simp [Pi.single_apply, hbl]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hvq : v ≫ Q.q.left = (tanPt Q.tB (𝟙 (Sp k)) gB.x (fun i => linQ Qs i l)).left := by
    have hm : (fibPt t x (g.x 1)).left ≫ Q.q.left = (homAt (𝟙 (Sp k)) (sub1 Qs 1) ≫ gB.x 1).left :=
      congrArg (fun f => f.left) (hQ 1)
    have h2 : tanPt Q.tB (𝟙 (Sp k)) gB.x (fun i => linQ Qs i l) =
        homAt (𝟙 (Sp k)) τ ≫ homAt (𝟙 (Sp k)) (sub1 Qs 1) ≫ gB.x 1 := by
      unfold tanPt
      rw [← Category.assoc, homAt_comp, hsub]
    rw [hvF, Category.assoc, hm, h2]
    rfl
  have hw := tanPt_isTan (t := Q.tB) (x0 := 𝟙 (Sp k)) (x := gB.x) (gB.chart.zero 1) (fun i => linQ Qs i l)
  obtain ⟨a, _, hu⟩ := gB.basis _ hw
  have c1 := comb_tanPt (gB.chart.zero 1) gB.B.G (gB.chart.law 1) (germ_tg gB) (fun i => linQ Qs i l)
  have c2 : IsCombAtG Q.tB (𝟙 (Sp k)) gB.tg (fun i => P i l)
      (tanPt Q.tB (𝟙 (Sp k)) gB.x (fun i => linQ Qs i l)).left := hvq ▸ hdiff
  exact (hu _ c1).trans (hu _ c2).symm
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
