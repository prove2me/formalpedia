-- Prove2me | solution 1 for GlobalTheory.frame_stabiliser_mulEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:10:46.554911+00:00
-- url     : https://prove2.me/submissions/90d4a06f-f858-4a2f-af42-7cb32f8d3f47

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_f4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryStabiliserOrthogonalSummand
import Definitions.hex_6c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnWittFrameBasisBlockGramStatement
import Definitions.hex_ab.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameActionMulEquivFiniteAdelicUnitary
import Theorems.hex_56.hex_7b.Thm_GlobalTheory_frameAct_mul_frame
import Theorems.hex_92.hex_6c.Thm_GlobalTheory_frameAct_one
import Theorems.hex_42.hex_94.Thm_GlobalTheory_frameAct_mul
import Theorems.hex_b3.hex_c0.Thm_GlobalTheory_frame_block_inj
import Theorems.hex_24.hex_a8.Thm_GlobalTheory_frameAct_col_inr
import Theorems.hex_4b.hex_01.Thm_GlobalTheory_frame_rep_iff
import Theorems.hex_55.hex_16.Thm_GlobalTheory_map_mul_equiv
import Theorems.hex_95.hex_b9.Thm_GlobalTheory_unitary_map_equiv
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ca.hex_10.Thm_GlobalTheory_unitary_stabiliser_orthogonal_summand
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
variable {R R' : Type} [CommRing R] [CommRing R']
  {N ι κ : Type} [Fintype N] [DecidableEq N] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {Q : Matrix N (ι ⊕ κ) R} {Qi : Matrix (ι ⊕ κ) N R}
namespace GlobalTheory
theorem _root_.solution (s : R →+* R) (s' : R' →+* R') (e : R ≃+* R')
    (he : ∀ a, e (s a) = s' (e a)) (J : Matrix N N R) (G : Matrix ι ι R) (G' : Matrix κ κ R)
    (h1 : Q * Qi = 1) (h2 : Qi * Q = 1)
    (hD : (Q.map s)ᵀ * J * Q = Matrix.fromBlocks G 0 0 G') (hG' : IsUnit G'.det)
    (U : Subgroup (GL N R)) (hU : ∀ g : GL N R, g ∈ U ↔ (g.1.map s)ᵀ * J * g.1 = J)
    (U' : Subgroup (GL ι R'))
    (hU' : ∀ g : GL ι R', g ∈ U' ↔ (g.1.map s')ᵀ * G.map e * g.1 = G.map e)
    (H : Subgroup U)
    (hH : ∀ x : U, x ∈ H ↔ ∀ b, x.1.1 *ᵥ (fun i => Q i (Sum.inr b)) = fun i => Q i (Sum.inr b)) :
    ∃ Φ : H ≃* U', ∀ (h : H) (y : U'),
      (∀ j, h.1.1.1 *ᵥ (fun l => Q l (Sum.inl j)) =
        ∑ i, e.symm (y.1.1 i j) • (fun l => Q l (Sum.inl i))) ↔ Φ h = y := by
  classical
  obtain ⟨hfwd, hbwd⟩ := unitary_stabiliser_orthogonal_summand R s N ι κ J G G' Q Qi h1 h2 hD hG'

  let yOf : Matrix N N R → Matrix ι ι R := fun M => (Qi * M * Q).toBlocks₁₁
  have yOf_frame : ∀ y, yOf (frameAct Q Qi y) = y := by
    intro y
    show (Qi * (Q * Matrix.fromBlocks y 0 0 (1 : Matrix κ κ R) * Qi) * Q).toBlocks₁₁ = y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qi Q, h2, Matrix.one_mul, Matrix.mul_one]
    exact Matrix.toBlocks_fromBlocks₁₁ _ _ _ _

  have memH : ∀ x : U, x ∈ H →
      ((yOf x.1.1).map s)ᵀ * G * yOf x.1.1 = G ∧ x.1.1 = frameAct Q Qi (yOf x.1.1) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hbwd x.1.1 ((hU x.1).1 x.2) ((hH x).1 hx)
    have hyx : yOf x.1.1 = y := by rw [hxy]; exact yOf_frame y
    rw [hyx]
    exact ⟨hy, hxy⟩

  let φ0 : H →* Matrix ι ι R :=
    { toFun := fun h => yOf h.1.1.1
      map_one' := by
        have h1' := yOf_frame 1
        rw [frameAct_one h1] at h1'
        exact h1'
      map_mul' := by
        intro a b
        obtain ⟨-, ha⟩ := memH a.1 a.2
        obtain ⟨-, hb⟩ := memH b.1 b.2
        show yOf (a.1.1.1 * b.1.1.1) = yOf a.1.1.1 * yOf b.1.1.1
        conv_lhs => rw [ha, hb, ← frameAct_mul h2, yOf_frame] }
  let φ1 : H →* GL ι R' :=
    (Units.map (e.mapMatrix (m := ι)).toMonoidHom).comp φ0.toHomUnits
  have φ1_val : ∀ h : H, ((φ1 h : GL ι R') : Matrix ι ι R') = (yOf h.1.1.1).map e := fun _ => rfl
  have memU' : ∀ h : H, φ1 h ∈ U' := by
    intro h
    rw [hU', φ1_val]
    exact unitary_map_equiv s s' e he G _ (memH h.1 h.2).1
  let Φ0 : H →* U' := φ1.codRestrict U' memU'
  have hinj : Function.Injective Φ0 := by
    intro a b hab
    have e1 : (yOf a.1.1.1).map e = (yOf b.1.1.1).map e := by
      rw [← φ1_val, ← φ1_val]
      exact congrArg (fun z : U' => ((z : GL ι R') : Matrix ι ι R')) hab
    have e2 : yOf a.1.1.1 = yOf b.1.1.1 := by
      ext i j
      exact e.injective (congrFun (congrFun e1 i) j)
    have e3 : a.1.1.1 = b.1.1.1 := by
      rw [(memH a.1 a.2).2, (memH b.1 b.2).2, e2]
    exact Subtype.ext (Subtype.ext (Units.ext e3))
  have hsurj : Function.Surjective Φ0 := by
    intro y
    have he' : ∀ a, e.symm (s' a) = s (e.symm a) := by
      intro a
      apply e.injective
      rw [RingEquiv.apply_symm_apply, he, RingEquiv.apply_symm_apply]
    have hGG : (G.map e).map e.symm = G := by
      ext i j; simp
    have hzu : ((((y : GL ι R') : Matrix ι ι R').map e.symm).map s)ᵀ * G *
        ((y : GL ι R') : Matrix ι ι R').map e.symm = G := by
      have h3 := unitary_map_equiv s' s e.symm he' (G.map e) _ ((hU' y.1).1 y.2)
      rwa [hGG] at h3
    have hinv : ∀ a b : U', a * b = 1 →
        ((a : GL ι R') : Matrix ι ι R').map e.symm * ((b : GL ι R') : Matrix ι ι R').map e.symm = 1 := by
      intro a b hab
      rw [← map_mul_equiv]
      have hab' : ((a : GL ι R') : Matrix ι ι R') * ((b : GL ι R') : Matrix ι ι R') = 1 := by
        have := congrArg (fun z : U' => ((z : GL ι R') : Matrix ι ι R')) hab
        exact this
      rw [hab']
      ext i j
      simp [Matrix.one_apply]
    let g : GL N R :=
      ⟨frameAct Q Qi (((y : GL ι R') : Matrix ι ι R').map e.symm),
        frameAct Q Qi ((((y⁻¹ : U') : GL ι R') : Matrix ι ι R').map e.symm),
        by rw [← frameAct_mul h2, hinv y y⁻¹ (mul_inv_cancel y), frameAct_one h1],
        by rw [← frameAct_mul h2, hinv y⁻¹ y (inv_mul_cancel y), frameAct_one h1]⟩
    have gU : g ∈ U := (hU g).2 (hfwd _ hzu)
    have gH : (⟨g, gU⟩ : U) ∈ H := (hH _).2 (fun b => frameAct_col_inr h2 _ b)
    refine ⟨⟨⟨g, gU⟩, gH⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    show (yOf (frameAct Q Qi (((y : GL ι R') : Matrix ι ι R').map e.symm))).map e = ((y : GL ι R') : Matrix ι ι R')
    rw [yOf_frame]
    ext i j
    simp
  let Φ : H ≃* U' := MulEquiv.ofBijective Φ0 ⟨hinj, hsurj⟩
  refine ⟨Φ, fun h y => ?_⟩
  have hΦ : (((Φ h : U') : GL ι R') : Matrix ι ι R') = (yOf h.1.1.1).map e := rfl
  obtain ⟨-, hh⟩ := memH h.1 h.2
  have hm : h.1.1.1 * Q = Q * Matrix.fromBlocks (yOf h.1.1.1) 0 0 (1 : Matrix κ κ R) := by
    conv_lhs => rw [hh]
    exact frameAct_mul_frame h2 _
  show (∀ j, h.1.1.1 *ᵥ (fun l => Q l (Sum.inl j)) =
      ∑ i, (((y : GL ι R') : Matrix ι ι R').map e.symm) i j • (fun l => Q l (Sum.inl i))) ↔ Φ h = y
  rw [frame_rep_iff]
  constructor
  · intro hc
    have hy : yOf h.1.1.1 = ((y : GL ι R') : Matrix ι ι R').map e.symm := by
      apply frame_block_inj h2
      intro l j
      rw [← hm]
      exact hc l j
    apply Subtype.ext
    apply Units.ext
    rw [hΦ, hy]
    ext i j
    simp
  · intro hΦy l j
    have hy : yOf h.1.1.1 = ((y : GL ι R') : Matrix ι ι R').map e.symm := by
      rw [← hΦy, hΦ]
      ext i j
      simp
    rw [hm, hy]
end GlobalTheory
