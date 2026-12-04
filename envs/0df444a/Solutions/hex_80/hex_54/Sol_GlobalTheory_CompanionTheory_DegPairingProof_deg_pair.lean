-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegPairingProof.deg_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:25:13.479272+00:00
-- url     : https://prove2.me/submissions/71dca87d-dc36-46e8-a0c9-f3eb1b1fa993

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_58.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreePairingIdentity
import Theorems.hex_1d.hex_00.Thm_GlobalTheory_CompanionTheory_DegPairingProof_locInf
import Theorems.hex_46.hex_62.Thm_GlobalTheory_CompanionTheory_DegPairingProof_locFin
import Theorems.hex_91.hex_fe.Thm_GlobalTheory_CompanionTheory_DegPairingProof_posLog_sz_le
import Theorems.hex_87.hex_4b.Thm_GlobalTheory_CompanionTheory_DegPairingProof_sum_bound
import Theorems.hex_b8.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_exists_leftInv__88410e6f6b62
import Theorems.hex_a9.hex_75.Thm_P2M_GlobalTheory_CompanionTheory_DegPairingProof_map_fromCols__79a5a73792f4
import Theorems.hex_d4.hex_16.Thm_GlobalTheory_CompanionTheory_DegPairingProof_fr_fromCols
import Theorems.hex_52.hex_1e.Thm_GlobalTheory_CompanionTheory_DegPairingProof_fr_leftInv
import Theorems.hex_ad.hex_cd.Thm_GlobalTheory_CompanionTheory_DegPairingProof_pair_inf
import Theorems.hex_7f.hex_c5.Thm_GlobalTheory_CompanionTheory_DegPairingProof_pair_fin
import Theorems.hex_75.hex_af.Thm_GlobalTheory_CompanionTheory_DegPairingProof_supp_sz
import Theorems.hex_e8.hex_9b.Thm_GlobalTheory_CompanionTheory_DegPairingProof_zmap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegPairingProof
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.DegPairingProof
theorem _root_.solution (hWF : WedgeF) (hWI : WedgeI) (hMF : MulF) (hMI : MulI) (hPF : PairF) (hPI : PairI)
    (hSz : SzFin) (hFS : FinSupp) (hL : LogAbsBasic) (hC : ConjPlaces) (x : GA E n) (d : GL (Fin n) E)
    {a b : ℕ} (B : Matrix (Fin n) (Fin a) E) (A : Matrix (Fin n) (Fin b) E)
    (hli : LinearIndependent E (fromCols B A)ᵀ) (hlB : LinearIndependent E Bᵀ)
    (h1 : (B.map (conjE E))ᵀ * (d⁻¹).val * B = 0) (h2 : (B.map (conjE E))ᵀ * (d⁻¹).val * A = 0)
    (h3 : (A.map (conjE E))ᵀ * (d⁻¹).val * B = 0) (hc : ((A.map (conjE E))ᵀ * (d⁻¹).val * A).det ≠ 0) :
    2 * (degG x (fromCols B A) - degG x B) ≤
      b * (Fintype.card (InfinitePlace E) * Real.posLog ((n : ℝ) * n) +
        logSizeM (twConj (thetaA E n) x (ratGL E n d))⁻¹.val) := by
  obtain ⟨-, -, π, ψ, hψn, hψ⟩ := hC E
  set Δ := (twConj (thetaA E n) x (ratGL E n d))⁻¹.val with hΔ
  set VU := fr x (fromCols B A) with hVU
  set V := fr x B with hV
  set U := fr x A with hU
  have hfc : VU = fromCols V U := fr_fromCols x B A
  set G := (A.map (conjE E))ᵀ * (d⁻¹).val * A with hG
  set cA := algebraMap E (Ad E) G.det with hcA
  have hdet : ∀ {K : Type} [CommRing K] (φ : Ad E →+* K), ((G.map (algebraMap E (Ad E))).map φ).det = φ cA :=
    fun φ => by
      rw [hcA, RingHom.map_det (algebraMap E (Ad E)) G]
      exact (RingHom.map_det φ _).symm
  have hcu : IsUnit cA := (isUnit_iff_ne_zero.2 hc).map _
  obtain ⟨L₁, hL₁⟩ := exists_leftInv' _ hli
  obtain ⟨L₂, hL₂⟩ := exists_leftInv' _ hlB
  obtain ⟨a1, a2, a3⟩ := hFS E (Fin n) (Fin a ⊕ Fin b) VU _ (fr_leftInv x _ L₁ hL₁)
  obtain ⟨b1, b2, b3⟩ := hFS E (Fin n) (Fin a) V _ (fr_leftInv x _ L₂ hL₂)
  have hs := sum_bound π (b : ℝ) (Real.posLog ((n : ℝ) * n))
    (fun v => Real.log (‖cV v cA‖ ^ 2))
    (fun v => Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (Δ p.1 p.2)‖ ^ 2))
    (fun v => Real.log (nI (VU.map (cV v)))) (fun v => Real.log (nI (V.map (cV v))))
    (fun w => Real.log ‖cW w cA‖)
    (fun w => Real.posLog (⨆ p : Fin n × Fin n, ‖cW w (Δ p.1 p.2)‖))
    (fun w => Real.log (nF (VU.map (cW w)))) (fun w => Real.log (nF (V.map (cW w))))
    ((hL E).1 _ hcu) (supp_sz hSz _)
    (a3.subset fun w hw h => hw (by
      show Real.log (nF (VU.map (cW w))) = 0
      rw [show nF (VU.map (cW w)) = 1 from h, Real.log_one]))
    (b3.subset fun w hw h => hw (by
      show Real.log (nF (V.map (cW w))) = 0
      rw [show nF (V.map (cW w)) = 1 from h, Real.log_one])) ?_ ?_
  · have hz := (hL E).2.2 G.det hc
    unfold logAbs at hz
    rw [← hcA] at hz
    rw [hz] at hs
    unfold degG
    unfold logSizeM
    have e1 : ∀ v, Real.log (nI (((x⁻¹ : GA E n).val * (fromCols B A).map (algebraMap E (Ad E))).map (cV v))) =
      Real.log (nI (VU.map (cV v))) := fun _ => rfl
    change 2 * (-(∑ v, Real.log (nI (VU.map (cV v))) + ∑ᶠ w, Real.log (nF (VU.map (cW w)))) -
      -(∑ v, Real.log (nI (V.map (cV v))) + ∑ᶠ w, Real.log (nF (V.map (cW w))))) ≤ _
    linarith
  · intro v
    have q1 := pair_inf hC x d B B v
    have q2 := pair_inf hC x d B A v
    have q3 := pair_inf hC x d A B v
    have q4 := pair_inf hC x d A A v
    rw [h1, zmap] at q1
    rw [h2, zmap] at q2
    rw [h3, zmap] at q3
    have hdc : ((U.map (cV v))ᴴ * Δ.map (cV v) * U.map (cV v)).det = cV v cA := by
      rw [q4]; exact hdet (cV v)
    have hc0 : cV v cA ≠ 0 := (hcu.map (cV v)).ne_zero
    have hmap : VU.map (cV v) = fromCols (V.map (cV v)) (U.map (cV v)) := by
      rw [hfc, map_fromCols']
    have hnz : nI (fromCols (V.map (cV v)) (U.map (cV v))) ≠ 0 := by rw [← hmap]; exact a1 v
    have h := locInf hWI hMI hPI (V.map (cV v)) (U.map (cV v)) (Δ.map (cV v)) q1 q2 q3 (b1 v) hnz
      (by rw [hdc]; exact hc0)
    rw [hdc, ← hmap] at h
    have h' := posLog_sz_le (Δ.map (cV v))
    have hb : (b : ℝ) * (Real.posLog ((n : ℝ) * n) + Real.posLog (sz (Δ.map (cV v)) ^ 2)) ≤
        b * (Real.posLog ((n : ℝ) * n) + Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (Δ p.1 p.2)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (by simpa using h') (Nat.cast_nonneg _)
    linarith
  · intro w
    have q1 := pair_fin hC x d B B π ψ hψ w
    have q2 := pair_fin hC x d B A π ψ hψ w
    have q3 := pair_fin hC x d A B π ψ hψ w
    have q4 := pair_fin hC x d A A π ψ hψ w
    rw [h1, zmap] at q1
    rw [h2, zmap] at q2
    rw [h3, zmap] at q3
    have hdc : (((U.map (cW (π w))).map (ψ w))ᵀ * Δ.map (cW w) * U.map (cW w)).det = cW w cA := by
      rw [q4]; exact hdet (cW w)
    have hc0 : cW w cA ≠ 0 := (hcu.map (cW w)).ne_zero
    have hmap : ∀ w', VU.map (cW w') = fromCols (V.map (cW w')) (U.map (cW w')) := fun w' => by
      rw [hfc, map_fromCols']
    have hnz : ∀ w', nF (fromCols (V.map (cW w')) (U.map (cW w'))) ≠ 0 := fun w' => by
      rw [← hmap]; exact a2 w'
    have h := locFin hWF hMF hPF (ψ w) (hψn w) (V.map (cW w)) (U.map (cW w)) (V.map (cW (π w)))
      (U.map (cW (π w))) (Δ.map (cW w)) q1 q2 q3 (b2 w) (hnz w) (b2 (π w)) (hnz (π w))
      (by rw [hdc]; exact hc0)
    rw [hdc, ← hmap, ← hmap] at h
    exact h
end GlobalTheory.CompanionTheory.DegPairingProof
