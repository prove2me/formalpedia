-- Prove2me | solution 1 for GlobalTheory.TwistedTransportProof.conj_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:29:42.97985+00:00
-- url     : https://prove2.me/submissions/e8375838-2eb9-4323-8a93-c1f14b91210f

import Mathlib
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_a8.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransportPrinc
import Definitions.hex_cb.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatioConjOfToricRatioConjugates
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomothetyLatSum
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassInvOfUnitTrivial
import Definitions.hex_05.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartEqOneOfLevel
import Definitions.hex_4d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValCoordOfMemHatOUnits
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_49.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedTransportOfLatClaims
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_TwistedTransportProof_exists_isLatSum_of_mk_eq
import Theorems.hex_09.hex_95.Thm_GlobalTheory_TwistedTransportProof_coordIn_eq
import Theorems.hex_da.hex_65.Thm_GlobalTheory_TwistedTransportProof_lv_ne_zero
import Theorems.hex_c5.hex_28.Thm_GlobalTheory_TwistedTransportProof_lv_mul_inv
import Theorems.hex_b0.hex_7e.Thm_GlobalTheory_TwistedTransportProof_key_alg
import Theorems.hex_65.hex_4e.Thm_Formalism_DivisionValues_StepBAux_key_alg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_CMVal_LUnit_modF_of_mem_hatOUnits
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_CMVal_OrderUnits_finPart_eq_one
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_a4.hex_ec.Thm_GlobalTheory_ClassInvAny_classInv_of_unit_trivial
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_57.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ToricSymbols_coe_conjChar
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_03.hex_9c.Thm_GlobalTheory_ToricRatioBridge_upIdele_eq
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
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
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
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
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
open GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols (IsTwistedSum IsSymbol conjChar classOf)
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (IsConjWt IsConjChar upIdele IsLatOf)
open GlobalTheory.ToricTransport (coordIn IsDatum TwistedTransport)
open GlobalTheory GlobalTheory.TwistedTransportProof
namespace GlobalTheory.TwistedTransportProof
theorem _root_.solution {K : Type} [Field K] [NumberField K] {d : ℕ} {δ : K} {ι : K →+* ℂ} (h2 : Module.finrank ℚ K = 2)
    (hd : 0 < d) (hδ : δ ^ 2 = -(d : K)) {g : ℂ ≃+* ℂ} {t : (Af K)ˣ} {Λ₀ Λ₁ : PeriodPair} {Ω₀ Ω₁ : ℂ}
    (hΩ₀ : Ω₀ ^ 12 = latDisc Λ₀) (hTT : TorsTransport ι g t Λ₀ Λ₁ Ω₀ Ω₁) (hC : LatConj)
    (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra K E] (I : Type) [Fintype I] (φ : I → E →+* ℂ) (s : ℕ)
    (κ : I → ℕ) (𝔣 : Ideal (OF E)) (Q : Finset (HeightOneSpectrum (OF E))) (χ : HChar E) (hD : IsDatum ι φ s κ 𝔣 Q χ)
    (κ' : I → ℕ) (χ' : HChar E) (hw : IsConjWt φ g κ κ') (hcc : IsConjChar φ s κ' g χ χ')
    (ψ : PicO (condQ 𝔣 Q) →* ℂˣ) (T T' : ℂ) (hT : IsTwistedSum φ s κ (condQ 𝔣 Q) χ ψ T)
    (hT' : IsTwistedSum φ s κ' (condQ 𝔣 Q) χ' (conjChar g ψ) T') :
    g (coordIn E d s κ Ω₀ T) =
      coordIn E d s κ Ω₁ ((((modF t : ℝ) : ℂ) ^ (∑ i, κ i))⁻¹ *
        (GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.lamF s χ' (upIdele K E t) * ((conjChar g ψ (classOf K (condQ 𝔣 Q) t) : ℂˣ) : ℂ))⁻¹ * T') := by
  classical
  obtain ⟨hU, hφ, hι, hs, -, h𝔣, hQ, hV⟩ := hD
  obtain ⟨hfin, S, hS, rfl⟩ := hT
  obtain ⟨-, S', hS', rfl⟩ := hT'
  have : Fintype (PicO (condQ 𝔣 Q)) := Fintype.ofFinite _
  obtain ⟨ct, hct⟩ : ∃ ct, classOf K (condQ 𝔣 Q) t = ct := ⟨_, rfl⟩
  rw [hct]
  have hct' : ct = QuotientGroup.mk (upIdele K E t) := by rw [← hct, GlobalTheory.ToricRatioBridge.upIdele_eq]; rfl
  set N : ℂ := ((modF t : ℝ) : ℂ) ^ (∑ i, κ i) with hN
  have hu0 := GlobalTheory.CMVal.OrderUnits.finPart_eq_one E I φ hφ s κ 𝔣 ∅ χ hU h𝔣 (fun q hq => by simp at hq) hV
  have hle : condQ 𝔣 Q ≤ condQ 𝔣 ∅ := by
    unfold condQ
    rw [Finset.prod_empty, mul_one]
    exact Ideal.mul_le_left
  have hχu : ∀ w ∈ hatOUnits (condQ 𝔣 Q), finPart χ w = 1 := fun w hw => hu0 w (hatOUnits_mono hle hw)
  have hχ'u : ∀ w ∈ hatOUnits (condQ 𝔣 Q), finPart χ' w = 1 := fun w hw => by
    have h1 := hcc.1 w
    have hm := GlobalTheory.CMVal.LUnit.modF_of_mem_hatOUnits hw
    simp only [GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport.lamF, hχu w hw, hm] at h1
    simpa using h1
  have hmk : ∀ q : PicO (condQ 𝔣 Q), (QuotientGroup.mk (q * ct⁻¹).out : PicO (condQ 𝔣 Q)) = QuotientGroup.mk (q.out * (upIdele K E t)⁻¹) := fun q => by
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', hct']
  choose S'' hS'' using fun q : PicO (condQ 𝔣 Q) => exists_isLatSum_of_mk_eq hφ s κ' (hmk q) (hS' (q * ct⁻¹))
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, coordIn_eq d s κ Ω₀, coordIn_eq d s κ Ω₁]
  simp only [Finset.mul_sum, map_sum]
  refine Fintype.sum_equiv (Equiv.mulRight ct⁻¹) _ _ fun q => ?_
  simp only [Equiv.coe_mulRight]
  have hg1 : g (GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.lamF χ s q.out) = lv χ' s q.out := (hcc.1 q.out).symm
  have hg2 := hC K d δ ι h2 hd hδ g t Λ₀ Λ₁ Ω₀ Ω₁ hΩ₀ hTT E I φ s 𝔣 Q ⟨hU, hφ, hι, hs, h𝔣, hQ⟩ κ κ' hw q.out (S q) (S'' q)
    (hS q) (hS'' q)
  have h' : (lv χ' s (q.out * (upIdele K E t)⁻¹))⁻¹ * S'' q 0 = (lv χ' s (q * ct⁻¹).out)⁻¹ * S' (q * ct⁻¹) 0 :=
    GlobalTheory.ClassInvAny.classInv_of_unit_trivial E I φ hφ s κ' (condQ 𝔣 Q) χ' hcc.2 hχ'u (q.out * (upIdele K E t)⁻¹) (q * ct⁻¹).out (S'' q)
      (S' (q * ct⁻¹)) (hmk q).symm (hS'' q) (hS' (q * ct⁻¹))
  rw [lv_mul_inv, eq_inv_mul_iff_mul_eq₀ (lv_ne_zero _ _ _)] at h'
  have hsplit : ∀ a b : ℂ, coordIn E d s κ Ω₀ 1 * (a * b * S q 0) = a * b * coordIn E d s κ Ω₀ (S q 0) := fun a b => by
    rw [coordIn_eq d s κ Ω₀ (S q 0)]; ring
  have e1 : ((conjChar g ψ (q * ct⁻¹) : ℂˣ) : ℂ) = g (ψ q) * (g (ψ ct))⁻¹ := by
    rw [GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
  rw [hsplit, map_mul, map_mul, map_inv₀, map_inv₀, hg1, hg2, coordIn_eq d s κ Ω₁ (N⁻¹ * S'' q 0), ← h', e1,
    GlobalTheory.IndefiniteRowSideFullHecke.ToricSymbols.coe_conjChar]
  have n1 := lv_ne_zero χ' s q.out
  have n2 := lv_ne_zero χ' s (q * ct⁻¹).out
  have n3 := lv_ne_zero χ' s (upIdele K E t)
  have n4 : g (ψ q) ≠ 0 := (map_ne_zero g).2 (Units.ne_zero _)
  have n5 : g (ψ ct) ≠ 0 := (map_ne_zero g).2 (Units.ne_zero _)
  exact key_alg _ _ _ _ _ _ _ _ n4 n5 n1 n2 n3
end GlobalTheory.TwistedTransportProof
