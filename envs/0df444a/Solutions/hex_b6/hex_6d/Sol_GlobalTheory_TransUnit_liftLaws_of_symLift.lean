-- Prove2me | solution 1 for GlobalTheory.TransUnit.liftLaws_of_symLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:10:02.948498+00:00
-- url     : https://prove2.me/submissions/ef5d84ed-28b2-4fb3-b2a0-6cc99ab227ae

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_15.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativity
import Theorems.hex_87.hex_83.Thm_GlobalTheory_TransUnit_Laws_sym_law
import Theorems.hex_d6.hex_68.Thm_GlobalTheory_TransUnit_Laws_mul_law
import Theorems.hex_40.hex_63.Thm_GlobalTheory_TransUnit_Laws_pairs_const
import Theorems.hex_d1.hex_53.Thm_GlobalTheory_TransUnit_Laws_pull_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_ac.hex_6c.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtThreePoints
import Theorems.hex_3c.hex_3f.Thm_GlobalTheory_FrameBiextId_formalPointSubstitutionSeries_valueAtTwoPoints
import Theorems.hex_10.hex_31.Thm_GlobalTheory_FrameBiextId_sq_ac
import Theorems.hex_74.hex_b4.Thm_GlobalTheory_FrameBiextId_sq_gen
import Theorems.hex_4c.hex_10.Thm_GlobalTheory_ThetaPullback_val_powGen
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_39.hex_35.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cube__6ab39bbe7291
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_2a.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_lift_transl
import Theorems.hex_32.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_cub
import Theorems.hex_d7.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_prod_two
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_99.hex_0c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sym_val
import Theorems.hex_6f.hex_ff.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_translPt_eq
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_72.hex_48.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_cub
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtThreePoints
attribute [local simp] GlobalTheory.FrameBiextId.formalPointSubstitutionSeries_valueAtTwoPoints
attribute [local simp] GlobalTheory.FrameBiextId.sq_ac
attribute [local simp] GlobalTheory.FrameBiextId.sq_gen
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open GlobalTheory GlobalTheory.TransUnit
open Laws
namespace GlobalTheory.TransUnit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (S : Scheme.{0}) (t : SAB H S), Function.Surjective (t.G ⊗ t.G).hom.appTop.hom → ∀ (wP : PrimTyG t), wP.IsGen → ∀ (k : ℕ) (a : baseOver S ⟶ t.G) (U : ThetaGrp t.G t.PP.L (k : ℤ) (baseOver S)), SymLift t.G t.PP.L (k : ℤ) k a U → ∀ (T : Over S) (σ : T ⟶ baseOver S) (z : T.left) (J : (T.left ⟶ t.G.left) → t.PP.L.ι), Good t.PP.L z J → LiftLaws (cubV t.cub z J) (fun p : T ⟶ t.G => val wP p.left z J) (fun p : T ⟶ t.G => GlobalTheory.CommPairing.tval U (lift σ p).left z J) (fun p : T ⟶ t.G => p ≫ t.act.act H.w0) (σ ≫ a) k := by
  intro E _ _ _ H S t hp wP hw k a U hU T σ z J hJ
  have := t.act.hom H.w0
  have hL := t.PP.isLB
  obtain ⟨ν, hν, hsym⟩ := sym_val hU
  obtain rfl := hU.pt_eq
  let T₀ := t.G ⊗ t.G
  let σ₀ : T₀ ⟶ baseOver S := Over.homMk T₀.hom (Category.comp_id _)
  have hσ : ∀ i : T ⟶ T₀, i ≫ σ₀ = σ := fun i => Over.OverMorphism.ext
    ((Over.w i).trans ((Over.w σ).symm.trans (Category.comp_id _)))
  let r : (T ⟶ T₀) → (T.left ⟶ T₀.left) := fun i => i.left
  let P : (T ⟶ T₀) → ((T₀ ⟶ t.G) →* (T ⟶ t.G)) := fun i => preHom i
  let b := fun x : T₀ ⟶ t.G => fs x.left
  let w₀ : (T₀ ⟶ t.G) →* (T₀ ⟶ t.G) := MonoidHom.mk' (· ≫ t.act.act H.w0) fun x y => MonObj.mul_comp x y _
  have hw₀ : ∀ i x, P i x ≫ t.act.act H.w0 = P i (w₀ x) := fun i x => Category.assoc _ _ _
  have hM := pairs_const hL hJ r T₀.hom hp fun i j => (Over.w i).trans (Over.w j).symm
  have C := isCub_cubV t.cub hJ
  have hl : ∀ (i : T ⟶ T₀) (x : T₀ ⟶ t.G), r i ≫ (lift σ₀ x).left = (lift σ (P i x)).left := fun i x => by
    rw [← hσ i]; exact congrArg (fun q => q.left) (comp_lift i σ₀ x)
  have hθ : ∀ x y z', (cube b x y z', fun i => cubV t.cub z J (P i x) (P i y) (P i z')) ∈ pairs hJ r := fun x y z' =>
    ⟨_, inferInstance, _, _, _, DVR.pullGen_isGen _ _ _ _ t.cub.isGen (lift x (lift y z')).left, prod_cub x y z' fs,
      fun i => val_cub t.cub i hJ x y z'⟩
  have hρ : ∀ x, (b x * (lam b x (w₀ x))⁻¹, fun i => val wP (P i x).left z J) ∈ pairs hJ r := fun x => by
    refine pull_mem hJ r hw x.left ?_ fun i => rfl
    refine (Fintype.prod_sum_type _).trans (congrArg₂ (· * ·) ?_ ?_)
    · simp only [Sum.elim_inl, Category.comp_id, zpow_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one, b]
    · have e := prod_cube₂ (𝟙 t.G) (t.act.act H.w0) fun q => fs (x.left ≫ q)
      simp only [← Over.comp_left, MonObj.comp_mul, MonObj.comp_one, Category.comp_id] at e
      simp only [Sum.elim_inr, zpow_neg, Finset.prod_inv_distrib]
      exact congrArg (·⁻¹) e
  have hs : ∀ x y : T ⟶ t.G, ∃ i, P i (fst t.G t.G) = x ∧ P i (snd t.G t.G) = y := fun x y =>
    ⟨lift x y, lift_fst x y, lift_snd x y⟩
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have e := (ThetaPullback.val_powGen U k (lift σ x).left hJ).symm.trans ((val_corr hJ hU.pow_eq _).trans (val_one _))
    rw [Finset.prod_range]
    refine Eq.trans (Finset.prod_congr rfl fun j _ => ?_) e
    rw [← Over.comp_left, lift_transl, MonObj.comp_pow]; rfl
  · have e := sym_law P b w₀ (w := fun p => p ≫ t.act.act H.w0) hw₀ _ hM C (ρ := fun p => val wP p.left z J) hθ hρ hs k
      (ν := fun p => val (L := t.PP.L)
      (φ := ![(snd (baseOver S) t.G).left, (snd (baseOver S) t.G ≫ (GrpObj.inv : t.G ⟶ t.G)).left])
      (ε := ![(k : ℤ), -k]) ν (lift σ p).left z J)
      (fun x => by
        refine pull_mem hJ r hν (lift σ₀ x).left ((prod_two _ _ _ _ _ fs).trans ?_) fun i => by rw [hl]
        rw [lift_snd, lift_snd_assoc, zpow_neg, zpow_natCast, zpow_natCast]; rfl) (σ ≫ U.pt)
    have e' := (hsym σ hJ).2
    apply Additive.ofMul.injective
    replace e := congrArg Additive.ofMul e
    replace e' := congrArg Additive.ofMul e'
    simp only [CommPairing.tval, ofMul_mul, ofMul_inv, ofMul_one] at e e' ⊢
    linear_combination (norm := abel) e + e'
  · refine mul_law P b w₀ (w := fun p => p ≫ t.act.act H.w0) hw₀ _ hM C (ρ := fun p => val wP p.left z J) hθ hρ hs k
      (φ := fun p => CommPairing.tval U (lift σ p).left z J) (a₀ := σ₀ ≫ U.pt)
      (fun i => (Category.assoc i σ₀ U.pt).symm.trans (congrArg (· ≫ U.pt) (hσ i))) fun x => ?_
    refine pull_mem hJ r (φ := ![(snd (baseOver S) t.G).left, (translPt t.G U.pt).left]) (ε := ![(k : ℤ), -k])
      (u := U.φ) U.isGen (lift σ₀ x).left ((prod_two _ _ _ _ _ fs).trans ?_)
      fun i => congrArg (fun q => CommPairing.tval U q z J) (hl i x)
    rw [lift_snd, translPt_eq, MonObj.comp_mul, lift_fst_assoc, lift_snd, zpow_neg, zpow_natCast, zpow_natCast]
end GlobalTheory.TransUnit
