-- Prove2me | solution 1 for UpperTheory.isCrystalline_triangular_iff_mem_finiteCocycles_of_charData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:08:05.498261+00:00
-- url     : https://prove2.me/submissions/0e716f18-4934-4c7a-a1d1-b6cc8b4020a9

import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_34.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PosExact
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_7e.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmRes
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_AdmSub
import Definitions.hex_aa.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineExtensionIffMemFiniteCocycles
import Definitions.hex_ed.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineUpperTriangularIffMemFiniteCocycles
import Definitions.hex_39.hex_be.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_FiltByRestrictScalarsOfResidualCharacters
import Definitions.hex_a2.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrystallineTriangularIffMemFiniteCocyclesOfCha
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_e0.hex_71.Thm_GlobalTheory_CrysExt_incl_tmul
import Theorems.hex_8f.hex_b4.Thm_GlobalTheory_DRFil_actVdR_tmul
import Theorems.hex_ee.hex_50.Thm_GlobalTheory_DeRhamCompare_co_tmul
import Theorems.hex_d4.hex_c8.Thm_GlobalTheory_ExpImage_Lifts_sub
import Theorems.hex_94.hex_9f.Thm_GlobalTheory_Pst_actSt_C
import Theorems.hex_85.hex_d2.Thm_GlobalTheory_Pst_actSt_X
import Theorems.hex_6d.hex_f5.Thm_GlobalTheory_Pst_monSt_apply
import Theorems.hex_de.hex_d6.Thm_GlobalTheory_Pst_phiSt_C
import Theorems.hex_b7.hex_e2.Thm_GlobalTheory_Pst_phiSt_X
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_60.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_ctr_tmul
import Theorems.hex_36.hex_fa.Thm_UpperTheory_V_Loc_chRep_apply
import Theorems.hex_58.hex_c8.Thm_UpperTheory_V_Loc_characterExtensionRep_apply
import Theorems.hex_85.hex_4f.Thm_UpperTheory_V_Loc_colRep_apply
import Theorems.hex_5e.hex_54.Thm_UpperTheory_V_Loc_contAction_chRep
import Theorems.hex_ac.hex_9e.Thm_UpperTheory_V_Loc_contAction_charExtension_of_continuous_cocycle
import Theorems.hex_98.hex_2e.Thm_UpperTheory_V_Loc_contAction_colRep
import Theorems.hex_ae.hex_d2.Thm_UpperTheory_V_Loc_contConstSMul_alg
import Theorems.hex_dd.hex_51.Thm_UpperTheory_V_Loc_cont_char_div
import Theorems.hex_f5.hex_b2.Thm_UpperTheory_V_Loc_continuous_triM
import Theorems.hex_59.hex_b7.Thm_UpperTheory_V_Loc_crUnr
import Theorems.hex_e1.hex_07.Thm_UpperTheory_V_Loc_isCrys_isDR_restrict_openSubgroup
import Theorems.hex_2a.hex_18.Thm_UpperTheory_V_Loc_isCrys_isDR_sub_quot
import Theorems.hex_b2.hex_e2.Thm_UpperTheory_V_Loc_posExact
import Theorems.hex_2c.hex_12.Thm_UpperTheory_V_Loc_twist_apply
import Theorems.hex_b7.hex_ce.Thm_UpperTheory_V_Loc_z1fMap
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
import Theorems.hex_5d.hex_0e.Thm_UpperTheory_filtBy_restrictScalars_of_residual_characters
import Theorems.hex_25.hex_6d.Thm_UpperTheory_isCrystalline_extension_iff_mem_finiteCocycles
import Theorems.hex_39.hex_59.Thm_UpperTheory_isCrystalline_upperTriangular_iff_mem_finiteCocycles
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.CrysExt.incl_tmul
attribute [local simp] GlobalTheory.DRFil.actVdR_tmul
attribute [local simp] GlobalTheory.DeRhamCompare.co_tmul
attribute [local simp] GlobalTheory.Pst.actSt_C
attribute [local simp] GlobalTheory.Pst.actSt_X
attribute [local simp] GlobalTheory.Pst.monSt_apply
attribute [local simp] GlobalTheory.Pst.phiSt_C
attribute [local simp] GlobalTheory.Pst.phiSt_X
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Loc.PosPhi.ctr_tmul
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module Topology UpperTheory.V.Loc UpperTheory.V.U3
private theorem coc {G B : Type} [Group G] [CommRing B] {κ : Fin 3 → G →* Bˣ} {x y z : G → B}
    {ρ : G →* GL (Fin 3) B}
    (h : ∀ g, (ρ g : Matrix (Fin 3) (Fin 3) B) = triM (fun i => κ i g) (x g) (y g) (z g)) :
    (∀ g g', x (g * g') = x g + ((κ 0 / κ 1) g : Bˣ) * x g') ∧
    ∀ g g', z (g * g') = z g + ((κ 0 / κ 2) g : Bˣ) * z g' + x g * ((κ 1 / κ 2) g : Bˣ) * y g' := by
  have e : ∀ (i j : Fin 3) g, (((κ i / κ j) g : Bˣ) : B) * κ j g = κ i g := fun i j g => by
    rw [← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]
  have m : ∀ g g', triM (fun i => κ i (g * g')) (x (g * g')) (y (g * g')) (z (g * g')) =
      triM (fun i => κ i g) (x g) (y g) (z g) * triM (fun i => κ i g') (x g') (y g') (z g') := fun g g' => by
    rw [← h, ← h, ← h, map_mul, Units.val_mul]
  refine ⟨fun g g' => ?_, fun g g' => ?_⟩
  · have h1 := congrFun (congrFun (m g g') 0) 1
    simp only [triM, Matrix.mul_apply, Fin.sum_univ_three, map_mul, Units.val_mul] at h1
    simp at h1
    apply (κ 1 g * κ 1 g').isUnit.mul_right_cancel
    rw [Units.val_mul, h1, ← e 0 1 g]
    ring
  · have h1 := congrFun (congrFun (m g g') 0) 2
    simp only [triM, Matrix.mul_apply, Fin.sum_univ_three, map_mul, Units.val_mul] at h1
    simp at h1
    apply (κ 2 g * κ 2 g').isUnit.mul_right_cancel
    rw [Units.val_mul, h1, ← e 0 2 g, ← e 1 2 g]
    ring
private theorem mem_ker_smul {E B V : Type} [Field E] [CommRing B] [Algebra E B] [AddCommGroup V] [Module B V]
    (π : B →ₐ[E] E) {a : B} (ha : π a = 0) (v : V) :
    a • v ∈ (RingHom.ker (π : B →+* E)) • (⊤ : Submodule B V) :=
  Submodule.smul_mem_smul (by simpa using ha) trivial
end

set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module Topology UpperTheory.V.Loc UpperTheory.V.U3
namespace UpperTheory
theorem _root_.solution :
    LocalPublishedTheorems → ∀ {l : ℕ} [Fact l.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (φ : G →* GQ l) (hφ : IsOpenEmbedding φ) {E : Type} [Field E] [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] [Algebra ℤ_[l] E] [IsScalarTower ℤ_[l] ℚ_[l] E] {B : Type} [CommRing B] [Algebra ℚ_[l] B] [Module.Finite ℚ_[l] B] [TopologicalSpace B] [IsModuleTopology ℚ_[l] B] [IsTopologicalRing B] [Algebra ℤ_[l] B] [IsScalarTower ℤ_[l] ℚ_[l] B] [Algebra E B] [IsScalarTower ℚ_[l] E B] (π : B →ₐ[E] E) (hπ : ∀ a, π a = 0 → IsNilpotent a) {e : ℕ} {ψ : G →* Eˣ} {κ : Fin 3 → G →* Bˣ}, Chars φ π e ψ κ → ∀ (x y z : G → B) (ρ : G →* GL (Fin 3) B), Continuous x → Continuous y → Continuous z → (∀ g, (ρ g : Matrix (Fin 3) (Fin 3) B) = triM (fun i => κ i g) (x g) (y g) (z g)) → (∀ g, π (x g) = 0) → IsCr φ (colRep ρ) → ∀ (z' : G → B) (ρ' : G →* GL (Fin 3) B), Continuous z' → (∀ g, (ρ' g : Matrix (Fin 3) (Fin 3) B) = triM (fun i => κ i g) (x g) (y g) (z' g)) → z' - z ∈ Z1 (chRep (κ 0 / κ 2)) ∧ (IsCr φ (colRep ρ') ↔ z' - z ∈ UpperTheory.V.Loc.finiteCocycles φ (chRep (κ 0 / κ 2))) := by
  intro hP l _ G _ _ _ φ hφ E _ _ _ _ _ B _ _ _ _ _ _ _ _ _ _ π hπ e ψ κ hκ x y z ρ hxc hyc hzc hρ hx0 hcr z' ρ' hzc' hρ'
  obtain ⟨hx, hz⟩ := coc hρ
  obtain ⟨-, hz'⟩ := coc hρ'
  have : Module.Finite E B := Module.Finite.of_restrictScalars_finite ℚ_[l] E B
  have := contConstSMul_alg (B := B) E
  have hZ : z' - z ∈ Z1 (chRep (κ 0 / κ 2)) := by
    refine ⟨hzc'.sub hzc, fun g h => ?_⟩
    simp only [Pi.sub_apply, hz, hz', chRep_apply]
    ring
  refine ⟨hZ, ?_⟩
  have w0 : wt1 0 = 1 := rfl
  have w1 : wt1 1 = 0 := rfl
  have w2 : wt1 2 = -1 := rfl
  have cd : ∀ i j, Continuous fun g => (((κ i / κ j) g : Bˣ) : B) := fun i j => cont_char_div (hκ.cont i) (hκ.cont j)
  have crk : ∀ i, IsCr φ (chRep (κ i)) := fun i =>
    crUnr φ hφ _ (contAction_chRep (hκ.cont i)) (e * wt1 i) fun g hg v => by
      rw [chRep_apply, hκ.ine g hg, smul_eq_mul]
  have crd : ∀ i j, IsCr φ (chRep (κ i / κ j)) := fun i j =>
    crUnr φ hφ _ (contAction_chRep (cd i j)) (e * wt1 i - e * wt1 j) fun g hg v => by
      rw [chRep_apply, MonoidHom.div_apply, hκ.ine g hg, hκ.ine g hg, zpow_sub, div_eq_mul_inv, smul_eq_mul]
  have red : ∀ i j g, π (((κ i / κ j) g : Bˣ) : B) = (((ψ ^ (wt1 i - wt1 j)) g : Eˣ) : E) := fun i j g => by
    have e1 : (((κ i / κ j) g : Bˣ) : B) * κ j g = κ i g := by
      rw [← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]
    have e2 := congrArg π e1
    rw [map_mul, hκ.red, hκ.red] at e2
    apply (ψ g ^ wt1 j).isUnit.mul_right_cancel
    rw [e2, ← Units.val_mul, MonoidHom.zpow_apply, ← zpow_add, sub_add_cancel]
  have hw : ∀ n : ℤ, 1 ≤ n → (ψ ^ n) ∈ {κ : G →* Eˣ | ∃ w : ℤ, 1 ≤ w ∧ HasWeight φ κ w} := fun n hn => by
    have := hκ.e_pos
    refine ⟨e * n, by nlinarith, ⊤, by simp, fun g _ hg => ?_⟩
    rw [MonoidHom.zpow_apply, hκ.wt g hg, zpow_mul, zpow_natCast]
  have cρ : ContAction (colRep ρ) := contAction_colRep (by
    simp only [hρ]
    exact continuous_triM hκ.cont hxc hyc hzc)
  have c2 := contAction_charExtension_of_continuous_cocycle (hκ.cont 0) (hκ.cont 1) hx hxc
  have cr2 : IsCr φ (ext2 (κ 0) (κ 1) x hx) := by
    let f : B × B →ₗ[ℚ_[l]] (Fin 3 → B) :=
      { toFun := fun v => ![v.1, v.2, 0]
        map_add' := fun v w => by ext i; fin_cases i <;> simp
        map_smul' := fun c v => by ext i; fin_cases i <;> simp }
    refine ((isCrys_isDR_sub_quot φ hφ _ _ c2 cρ f fun g v => ?_).1 fun v w h => ?_).1 hcr
    · ext i
      fin_cases i <;> simp [f, characterExtensionRep_apply, colRep_apply, hρ, triM, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · exact Prod.ext (congrFun h 0) (congrFun h 1)
  have hxf := (UpperTheory.isCrystalline_extension_iff_mem_finiteCocycles φ hφ _ _ (hκ.cont 0) (hκ.cont 1) x hx hxc (crk 0) (crk 1)).1 cr2
  have ed : (κ 0 / κ 2) / (κ 1 / κ 2) = κ 0 / κ 1 := div_div_div_cancel_right _ _ _
  have hx' : ∀ g h, x (g * h) = x g + (((κ 0 / κ 2) / (κ 1 / κ 2)) g : Bˣ) * x h := by rw [ed]; exact hx
  have eM : twist (κ 2)⁻¹ (ext2 (κ 0) (κ 1) x hx) = ext2 (κ 0 / κ 2) (κ 1 / κ 2) x hx' := by
    refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
    simp only [twist_apply, characterExtensionRep_apply, div_eq_mul_inv, MonoidHom.mul_apply, Units.val_mul, Prod.smul_mk, smul_eq_mul]
    ext <;> simp only [] <;> ring
  have k1 := (UpperTheory.isCrystalline_upperTriangular_iff_mem_finiteCocycles φ hφ κ hκ.cont x y z ρ hxc hyc hzc hρ hx cr2 (crk 2)).1 hcr
  have k2 := UpperTheory.isCrystalline_upperTriangular_iff_mem_finiteCocycles φ hφ κ hκ.cont x y z' ρ' hxc hyc hzc' hρ' hx cr2 (crk 2)
  rw [eM] at k1 k2
  set M := ext2 (κ 0 / κ 2) (κ 1 / κ 2) x hx' with hM
  have cM : ContAction M := contAction_charExtension_of_continuous_cocycle (cd 0 2) (cd 1 2) hx' hxc
  have crM : IsCr φ M :=
    (UpperTheory.isCrystalline_extension_iff_mem_finiteCocycles φ hφ _ _ (cd 0 2) (cd 1 2) x hx' hxc (crd 0 2) (crd 1 2)).2 (by rw [ed]; exact hxf)
  have cχ := contAction_chRep (cd 0 2)
  have inl : ∀ g v, LinearMap.inl E B B (chRep (κ 0 / κ 2) g v) = M g (LinearMap.inl E B B v) := fun g v => by
    simp [hM, characterExtensionRep_apply, chRep_apply]
  have pχ : Positive φ (resCoef E (chRep (κ 0 / κ 2))) := by
    refine ⟨(isCrys_isDR_restrict_openSubgroup φ hφ _ cχ).1 (crd 0 2), UpperTheory.filtBy_restrictScalars_of_residual_characters π hπ _ _ (fun _ : Unit => (1 : B))
      (fun _ => ψ ^ (wt1 0 - wt1 2)) (by simp) (fun _ => hw _ (by decide)) fun g _ => ?_⟩
    have := mem_ker_smul π (a := ((κ 0 / κ 2) g : Bˣ) - algebraMap E B ((ψ ^ (wt1 0 - wt1 2)) g : Eˣ))
      (by rw [map_sub, red, AlgHom.commutes]; simp) (1 : B)
    rwa [sub_smul, algebraMap_smul] at this
  have pM : Positive φ (resCoef E M) := by
    refine ⟨(isCrys_isDR_restrict_openSubgroup φ hφ _ cM).1 crM, UpperTheory.filtBy_restrictScalars_of_residual_characters π hπ _ _ (![(1, 0), (0, 1)] : Fin 2 → B × B)
      ![ψ ^ (wt1 0 - wt1 2), ψ ^ (wt1 1 - wt1 2)] ?_ (fun j => ?_) fun g j => ?_⟩
    · refine eq_top_iff.2 fun v _ => ?_
      have : v = v.1 • ((1, 0) : B × B) + v.2 • ((0, 1) : B × B) := by simp
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · fin_cases j
      · exact hw _ (by decide)
      · exact hw _ (by decide)
    · have t : ∀ i (v : B × B), _ := fun i v =>
        mem_ker_smul π (a := ((κ i / κ 2) g : Bˣ) - algebraMap E B ((ψ ^ (wt1 i - wt1 2)) g : Eˣ))
          (by rw [map_sub, red, AlgHom.commutes]; simp) v
      fin_cases j
      · convert t 0 (1, 0) using 1
        rw [sub_smul, algebraMap_smul]
        simp [hM, characterExtensionRep_apply]
      · convert add_mem (t 1 (0, 1)) (mem_ker_smul π (a := x g * ((κ 1 / κ 2) g : Bˣ))
          (by rw [map_mul, hx0, zero_mul]) ((1, 0) : B × B)) using 1
        rw [sub_smul, algebraMap_smul]
        simp [hM, characterExtensionRep_apply]
  have dif : (fun g => (z' g, y g)) - (fun g => (z g, y g)) = fun g => LinearMap.inl E B B ((z' - z) g) := by
    funext g
    simp
  rw [k2]
  constructor
  · intro h
    have h1 := sub_mem h k1
    rw [dif] at h1
    have h2 := (z1fMap φ M (resCoef E M)).2 LinearMap.id (fun _ _ => rfl) _ h1
    have h3 := (posExact hP φ hφ (resCoef E (chRep (κ 0 / κ 2))) (resCoef E M) cχ cM pχ (LinearMap.inl E B B) inl).2 LinearMap.inl_injective pM _ hZ h2
    exact (z1fMap φ (resCoef E (chRep (κ 0 / κ 2))) (chRep (κ 0 / κ 2))).2 LinearMap.id (fun _ _ => rfl) _ h3
  · intro h
    have h1 := (z1fMap φ _ M).2 ((LinearMap.inl E B B).restrictScalars ℚ_[l]) inl _ h
    have h2 := add_mem h1 k1
    convert h2 using 1
    funext g
    simp
end UpperTheory
