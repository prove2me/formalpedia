-- Prove2me | solution 1 for GlobalTheory.UnitaryTheta.const_sq_of_det_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:54:58.166977+00:00
-- url     : https://prove2.me/submissions/853d9e77-fe56-45f7-9df6-6dd93979b2a5

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareOrthoProductThetaEqProd
import Definitions.hex_94.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpec
import Definitions.hex_f1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
import Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralHeisKerSumDiag
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDet
import Theorems.hex_60.hex_90.Thm_GlobalTheory_UnitaryTheta_isSemichar_of_fixed
import Theorems.hex_b5.hex_ef.Thm_GlobalTheory_UnitaryTheta_ph_const_mul_det
import Theorems.hex_76.hex_f3.Thm_GlobalTheory_UnitaryTheta_sq_eq_of_ph
import Theorems.hex_1c.hex_4b.Thm_GlobalTheory_UnitaryTheta_exists_unitary
import Theorems.hex_eb.hex_f9.Thm_GlobalTheory_UnitaryTheta_exists_bounded_domain
import Theorems.hex_02.hex_8e.Thm_GlobalTheory_UnitaryTheta_normSq_ne_zero
import Theorems.hex_a9.hex_8d.Thm_GlobalTheory_UnitaryTheta_pullB_mem
import Theorems.hex_ef.hex_24.Thm_GlobalTheory_UnitaryTheta_iop_eq_zero
import Theorems.hex_18.hex_27.Thm_GlobalTheory_UnitaryTheta_normSq_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_19.hex_39.Thm_GlobalTheory_OnCoord_coords_of_orthonormal_basis
import Theorems.hex_2f.hex_bf.Thm_GlobalTheory_ThetaInter_discrete_of_selfDual
import Theorems.hex_62.hex_ee.Thm_GlobalTheory_ThetaInter_exists_basis
import Theorems.hex_a1.hex_a1.Thm_GlobalTheory_ThetaInter_isHerm_sesqOf
import Theorems.hex_24.hex_51.Thm_GlobalTheory_ThetaInter_klat_facts
import Theorems.hex_de.hex_c0.Thm_GlobalTheory_ThetaInter_span_inf_eq_top
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_ThetaLine_theta_line
import Theorems.hex_1b.hex_b5.Thm_GlobalTheory_UnitaryTheta_area_pos
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_f1.hex_e3.Thm_GlobalTheory_UnitaryTheta_isPosHerm_formV
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_89.hex_5c.Thm_GlobalTheory_theta_translation_intertwiner_unitary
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
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open GlobalTheory GlobalTheory.UnitaryTheta
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum MeasureTheory GlobalTheory.Phase
open scoped BigOperators
namespace GlobalTheory.UnitaryTheta
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hC : Crv D cc δ) (t0 : ℂ)
    (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D cc δ) t0) (N N' r : ℕ) (b b' : Fin r → Matrix (Fin N') (Fin N) D.host.E)
    (hb : OnB D b) (hb' : OnB D b') (G : Matrix (Fin r) (Fin r) ℂ)
    (hG : ∀ i j, G i j = D.host.φ₀ (((hYY D (b' j) (b i) : D.host.K)) : D.host.E))
    (hd : (1 - G.conjTranspose).det ≠ 0) :
    ∃ c ζ : ℂ, IsMu ζ ∧ c ^ 2 = ζ * G.det ∧
      pullB D (tor0 D cc δ) b' (GL3Theta.th0 (lamOf D cc δ) t0) = fun z => c *
        Iop D (tor0 D cc δ) (LaB D (tor0 D cc δ) b) (LaB D (tor0 D cc δ) b')
          (pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0)) z := by
  have hG1 := (GlobalTheory.InducedType.induced_type D).1
  have harea : 0 < area (tor0 D cc δ).abelian₂ := area_pos D cc δ hC
  have hK : KLat D (tor0 D cc δ) (LaB D (tor0 D cc δ) b) := Or.inl ⟨r, b, hb, rfl⟩
  have hK' : KLat D (tor0 D cc δ) (LaB D (tor0 D cc δ) b') := Or.inl ⟨r, b', hb', rfl⟩
  obtain ⟨hline, -, hint, -, hfg, hspan, -⟩ := GlobalTheory.ThetaLine.theta_line D hG1 cc δ hC N N' _ hK
  obtain ⟨hline', -, hint', -⟩ := GlobalTheory.ThetaLine.theta_line D hG1 cc δ hC N N' _ hK'
  obtain ⟨hθ, hθ0, hθn⟩ := pullB_mem D cc δ hC t0 ht N N' r b hb
  obtain ⟨hθ', -, hθn'⟩ := pullB_mem D cc δ hC t0 ht N N' r b' hb'
  obtain ⟨-, hI, hIn, hII⟩ := GlobalTheory.theta_translation_intertwiner_unitary D cc δ hC N N' _ _ hK hK' _ hθ
  obtain ⟨hGG, a, ha, hadet⟩ := exists_unitary D cc δ N N' r b b' hb hb' G hG
  obtain ⟨-, -, hH, hmem, -⟩ := GlobalTheory.OnCoord.coords_of_orthonormal_basis D hG1 cc δ N N' r b hb
  obtain ⟨-, -, hH', hmem', -⟩ := GlobalTheory.OnCoord.coords_of_orthonormal_basis D hG1 cc δ N N' r b' hb'
  have hθa : pullB D (tor0 D cc δ) b' (GL3Theta.th0 (lamOf D cc δ) t0) =
      fun z => pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0) (a z) := by
    funext z; simp only [pullB, ha]
  have hau : ∀ z w, Hf D (tor0 D cc δ) (a z) (a w) = Hf D (tor0 D cc δ) z w := by
    intro z w; rw [Hf, Hf, hH, hH']; simp only [ha]
  have haA : ∀ z, z ∈ LaB D (tor0 D cc δ) b' ↔ a z ∈ LaB D (tor0 D cc δ) b := by
    intro z; rw [hmem, hmem']; simp only [ha]
  have hnz := fun h => normSq_ne_zero D cc δ hC hK hθ h
  have hdisc := GlobalTheory.ThetaInter.discrete_of_selfDual (GlobalTheory.ThetaInter.isHerm_sesqOf D (tor0 D cc δ) N N')
    (GlobalTheory.ThetaInter.klat_facts hC hK).2.2.1 hfg
  rw [← hθn] at hθn'
  generalize LaB D (tor0 D cc δ) b = A at *
  generalize LaB D (tor0 D cc δ) b' = A' at *
  generalize pullB D (tor0 D cc δ) b (GL3Theta.th0 (lamOf D cc δ) t0) = θ at *
  generalize pullB D (tor0 D cc δ) b' (GL3Theta.th0 (lamOf D cc δ) t0) = θ' at *
  generalize tor0 D cc δ = T at *
  have hθne : θ ≠ 0 := fun h => by rw [h] at hθ0; exact zero_ne_one hθ0
  have hIne : Iop D T A A' θ ≠ 0 := fun h => by
    apply hθne
    rw [← hII, h]
    funext z
    simp [Iop, U]
  have hn : (A.addSubgroupOf A').index ≠ 0 := fun h => hIne (iop_eq_zero D T _ _ _ h)
  have hn' : (A'.addSubgroupOf A).index ≠ 0 := fun h => hθne (hII ▸ iop_eq_zero D T _ _ _ h)
  obtain ⟨c, hc⟩ := hline' θ' hθ' _ hI hIne
  have : Countable A := countable_of_Lindelof_of_discrete
  have hfi : ((A ⊓ A').addSubgroupOf A).FiniteIndex := ⟨by rwa [AddSubgroup.inf_addSubgroupOf_left]⟩
  have : (A'.addSubgroupOf A).FiniteIndex := ⟨hn'⟩
  have hsp := GlobalTheory.ThetaInter.span_inf_eq_top (A₁ := A') hspan
  rw [inf_comm] at hsp
  obtain ⟨n, β, hβ⟩ := GlobalTheory.ThetaInter.exists_basis (A := A ⊓ A')
    (DiscreteTopology.of_subset hdisc (inf_le_left : A ⊓ A' ≤ A)) hsp
  have hFd := exists_bounded_domain volume β hβ
  have hbd := ZSpan.fundamentalDomain_isBounded β
  have : Countable ↥(A ⊓ A') := (AddSubgroup.inclusion_injective (inf_le_left : A ⊓ A' ≤ A)).countable
  have hc1 : ‖c‖ = 1 := by
    have e := hθn'
    rw [hc, normSq_smul, hIn] at e
    have e2 : ‖c‖ ^ 2 = 1 := mul_left_eq_self₀.1 e |>.resolve_right (hnz hθne)
    exact (sq_eq_sq₀ (norm_nonneg c) zero_le_one).1 (by rw [e2, one_pow])
  have hHp := isPosHerm_formV D T N N' harea
  have hal : ∀ x : VC D N N', al D T x = 1 ∨ al D T x = -1 := fun x => by
    unfold al
    rcases Int.even_or_odd (round (Real.sqrt D.host.d / 2 * (Hf D T x x).re)) with h | h
    · exact Or.inl h.neg_one_zpow
    · exact Or.inr h.neg_one_zpow
  have hsc : IsSemichar (formV D T N N') A (al D T) :=
    isSemichar_of_fixed _ hHp A _ (fun x _ => hal x) hint θ hθne hθ.2
  have : (A.addSubgroupOf A').FiniteIndex := ⟨hn⟩
  have : Fintype (A' ⧸ A.addSubgroupOf A') := Fintype.ofFinite _
  have hpos : 0 < (Real.sqrt ((A.addSubgroupOf A').index : ℝ))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)))
  have hph := ph_const_mul_det volume (formV D T N N') hHp a hau (by rwa [hadet]) A (A ⊓ A') hfg inf_le_left hfi
    (fun y hy => (haA y).1 hy.2) (al D T) hsc (fun y _ => by simp only [al, hau]) _ hFd
    (hFd.measure_ne_zero (NeZero.ne _)) hbd.measure_lt_top.ne θ
    (fun F hF hF' => hline F ⟨hF, hF'⟩ θ hθ hθne)
    (fun q : A' ⧸ A.addSubgroupOf A' => ((Quotient.out q : A') : VC D N N'))
    (fun q y hy => hint' _ (Quotient.out q : A').2 y hy.2) (QuotientAddGroup.mk 0)
    (fun q => by
      rw [← AddSubgroup.mem_addSubgroupOf, ← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.out_eq',
        QuotientAddGroup.mk_zero])
    (c * ((Real.sqrt ((A.addSubgroupOf A').index : ℝ))⁻¹ : ℝ)) (fun z => by
      have e := congrFun (hθa.symm.trans hc) z
      simp only [Pi.smul_apply, smul_eq_mul, Iop, finsum_eq_sum_of_fintype] at e
      rw [e, mul_assoc, Complex.ofReal_inv]
      rfl)
  rw [hadet] at hph
  obtain ⟨ζ, hζ, hsq⟩ := sq_eq_of_ph G hGG hd c hc1 _ hpos hph
  exact ⟨c, ζ, hζ, hsq, hc⟩
end GlobalTheory.UnitaryTheta
