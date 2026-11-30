-- Prove2me | solution 1 for GlobalTheory.CMVal.LatEnt.exists_isLatSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:22.054844+00:00
-- url     : https://prove2.me/submissions/1c152453-bed2-4e33-9fa4-f0ea4bd8c653

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_06.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableZterm
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserIdeleMultiplicativeOnIdealsStatement
import Definitions.hex_aa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralResidueSystemFiniteAdelesModStatement
import Definitions.hex_a3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnitCongruenceSubgroupRelIndexNeZeroStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicRingClassLatticeOneEqOrderStatement
import Definitions.hex_86.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmRingClassOrderUnitsEqMaxRealSubfieldUnitsStatement
import Definitions.hex_5b.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingClassGroupOfConductorNeZero
import Definitions.hex_bf.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEntireLatticeSumOfHeckeLContinuation
import Theorems.hex_b1.hex_25.Thm_GlobalTheory_CMVal_LatEnt_indicator_hatO_mul
import Theorems.hex_b6.hex_ba.Thm_GlobalTheory_CMVal_LatEnt_order_entire
import Theorems.hex_33.hex_d0.Thm_GlobalTheory_CMVal_LatEnt_exists_hchar
import Theorems.hex_cb.hex_2c.Thm_GlobalTheory_CMVal_LatEnt_sum_char
import Theorems.hex_9e.hex_ae.Thm_GlobalTheory_CMVal_LatEnt_zterm_princ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_4b.Thm_GlobalTheory_CMVal_LatEnt_differentiable_zterm
import Theorems.hex_0d.hex_f7.Thm_GlobalTheory_CMVal_LatEnt_out_mk
import Theorems.hex_5f.hex_c5.Thm_GlobalTheory_CMVal_LatEnt_zterm_mul
import Theorems.hex_a5.hex_b8.Thm_GlobalTheory_CMVal_PicFin_finite_picO
import Theorems.hex_d0.hex_34.Thm_GlobalTheory_CMVal_PicFin_mem_sup
import Theorems.hex_f7.hex_63.Thm_GlobalTheory_CMVal_algebraMap_mem_hatO
import Theorems.hex_13.hex_2c.Thm_GlobalTheory_CMVal_algebraMap_mem_orderC
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_51.hex_30.Thm_GlobalTheory_CMVal_out_mem_lattice
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f0.hex_7f.Thm_GlobalTheory_T_cmRingClassOrder_units_eq_maxRealSubfield_units
import Theorems.hex_05.hex_71.Thm_GlobalTheory_T_idelicRingClassLattice_one_eq_order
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain GlobalTheory.CMVal
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.LatEnt
variable {E : Type} [Field E] [NumberField E] {r : HeightOneSpectrum (𝓞 E) → WithZero (Multiplicative ℤ)} {χ : HChar E}
namespace GlobalTheory.CMVal.LatEnt
theorem _root_.solution : (∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ) (m : I → ℤ) (χ : HChar E), IsCMType φ → IsUnitary χ → HasInf χ φ m → (∃ i, m i ≠ 0) → ∃ Λ, IsHeckeL χ Λ) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ → ∀ (s : ℕ) (κ : I → ℕ) (𝔣 c : Ideal (OF E)) (χ : HChar E), UnramFin E → 1 ≤ s → IsBaseCond 𝔣 → 𝔣 ∣ c → c ≠ ⊥ → IsUnitary χ → HasInf χ φ (fun i => (κ i : ℤ) + s) → (∀ y ∈ hatOUnits c, finPart χ y = 1) → ∀ y : (Af E)ˣ, ∃ S, IsLatSum φ (2 * s) κ (lattice c y) S := by
  classical
  intro hL E _ _ _ I _ φ hφ s κ 𝔣 c χ _ hs h𝔣 hd hc hu hi hχ y
  have := PicFin.finite_picO E c hc
  have := Fintype.ofFinite (PicO c →* ℂˣ)
  obtain ⟨i₀, -⟩ := hφ (Classical.arbitrary _)
  have hcard : (Fintype.card (PicO c →* ℂˣ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  choose η hηu hηi hηf using fun θ : PicO c →* ℂˣ => exists_hchar hc θ
  have hex : ∀ θ, ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧ ∀ s : ℂ, 1 < s.re →
      QSum (hatOUnits c) ({z : (Af E)ˣ | (z : Af E) ∈ hatO c}.indicator (zterm (χ * η θ) s)) (Z s) := fun θ => by
    have h1 : IsUnitary (χ * η θ) := fun x => by
      show ‖((χ.1 x * (η θ).1 x : ℂˣ) : ℂ)‖ = 1
      rw [Units.val_mul, norm_mul, hu x, hηu θ x, one_mul]
    obtain ⟨Λ, hΛ⟩ := hL E I φ _ (χ * η θ) hφ h1 (fun k => by
      rw [Formalism.L2.Host.HChar.inf_mul, hηi, mul_one]; exact hi k) ⟨i₀, by omega⟩
    refine order_entire h1 hΛ hc fun u hu => ?_
    rw [finPart_mul, hχ u hu, hηf, (QuotientGroup.eq_one_iff u).2 (Subgroup.mem_sup_right hu), map_one, one_mul]
  choose Z hZ hZs using hex
  refine ⟨fun σ => zterm χ (s + σ) y * ((Fintype.card (PicO c →* ℂˣ) : ℂ)⁻¹ *
    ∑ θ : PicO c →* ℂˣ, (θ (QuotientGroup.mk y) : ℂ) * Z θ (s + σ)), ?_, fun σ hσ => ?_⟩
  · have h0 : Differentiable ℂ fun σ : ℂ => (s : ℂ) + σ := by fun_prop
    exact ((differentiable_zterm χ y).comp h0).mul (Differentiable.const_mul
      (Differentiable.fun_sum fun θ _ => ((hZ θ).comp h0).const_mul _) _)
  have hσ' : 1 < ((s : ℂ) + σ).re := by simpa using hσ
  let F : (Af E)ˣ → ℂ := fun z => if (QuotientGroup.mk (y * z) : PicO c) = 1 then
    {z : (Af E)ˣ | (z : Af E) ∈ hatO c}.indicator (zterm χ (s + σ)) z else 0
  have hF : ∀ g, ∀ u ∈ hatOUnits c, F (g * u) = F g := fun g u hu => by
    simp only [F]
    rw [indicator_hatO_mul hχ _ g u hu, ← mul_assoc, QuotientGroup.mk_mul _ (y * g) u,
      (QuotientGroup.eq_one_iff u).2 (Subgroup.mem_sup_right hu), mul_one]
  have h1 : HasSum (fun q : (Af E)ˣ ⧸ hatOUnits c => F q.out) ((Fintype.card (PicO c →* ℂˣ) : ℂ)⁻¹ *
      ∑ θ : PicO c →* ℂˣ, (θ (QuotientGroup.mk y) : ℂ) * Z θ (s + σ)) := by
    refine ((hasSum_sum fun θ _ => (hZs θ _ hσ').mul_left (θ (QuotientGroup.mk y) : ℂ)).mul_left _).congr_fun fun q => ?_
    have e : ∀ θ : PicO c →* ℂˣ, (θ (QuotientGroup.mk y) : ℂ) *
        {z : (Af E)ˣ | (z : Af E) ∈ hatO c}.indicator (zterm (χ * η θ) (s + σ)) q.out =
        (θ (QuotientGroup.mk (y * q.out)) : ℂ) *
          {z : (Af E)ˣ | (z : Af E) ∈ hatO c}.indicator (zterm χ (s + σ)) q.out := fun θ => by
      simp only [Set.indicator_apply]
      split_ifs
      · rw [zterm, zterm, finPart_mul, hηf, QuotientGroup.mk_mul, map_mul, Units.val_mul, Units.val_mul]
        ring
      · simp
    simp only [e, F]
    rw [← Finset.sum_mul, sum_char]
    split_ifs
    · rw [inv_mul_cancel_left₀ hcard]
    · simp
  let P : Eˣ →* (Af E)ˣ := Units.map (algebraMap E (Af E)).toMonoidHom
  let A : modUnits (lattice c y) → Eˣ := fun q => Units.mk0 q.1.out (out_mem_lattice q).2
  let f : modUnits (lattice c y) → (Af E)ˣ ⧸ hatOUnits c := fun q => QuotientGroup.mk (P (A q) * y⁻¹)
  have hO : ∀ a : Eˣ, ((P a : (Af E)ˣ) : Af E) ∈ hatO c → (a : E) ∈ orderC c := fun a ha => by
    rw [← SetLike.mem_coe, ← GlobalTheory.T.idelicRingClassLattice_one_eq_order E c hc, mem_lattice, inv_one, Units.val_one, mul_one]
    exact ha
  have hf : Function.Injective f := fun q q' h => by
    have h2 := QuotientGroup.eq.1 h
    rw [show (P (A q) * y⁻¹)⁻¹ * (P (A q') * y⁻¹) = P (A q' * (A q)⁻¹) by
      rw [map_mul, map_inv]; simp [mul_comm, mul_left_comm, mul_assoc]] at h2
    obtain ⟨u, hu⟩ := GlobalTheory.T.cmRingClassOrder_units_eq_maxRealSubfield_units E 𝔣 c h𝔣 hd _ (A q' * (A q)⁻¹).ne_zero (hO _ h2.1) (by
      rw [← Units.val_inv_eq_inv_val]
      exact hO _ (by rw [map_inv]; exact h2.2))
    refine Subtype.ext ?_
    rw [← q.1.out_eq, ← q'.1.out_eq]
    refine Quotient.sound ⟨u, ?_⟩
    rw [← hu]
    show ((A q' : Eˣ) : E) = _ * ((A q : Eˣ) : E)
    rw [← Units.val_mul, inv_mul_cancel_right]
  rw [← hf.hasSum_iff] at h1
  · refine (h1.mul_left (zterm χ (s + σ) y)).congr_fun fun q => ?_
    show _ = _ * F (QuotientGroup.mk (P (A q) * y⁻¹) : _ ⧸ hatOUnits c).out
    rw [out_mk hF]
    simp only [F]
    rw [if_pos, Set.indicator_of_mem (s := {z : (Af E)ˣ | (z : Af E) ∈ hatO c}) (out_mem_lattice q).1, ← zterm_mul,
      mul_comm (P (A q)) y⁻¹, mul_inv_cancel_left]
    · exact (zterm_princ hφ hi σ (A q)).symm
    · rw [mul_comm, inv_mul_cancel_right]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_sup_left ⟨_, rfl⟩)
  · intro q hq
    by_contra hne
    have h2 : (QuotientGroup.mk (y * q.out) : PicO c) = 1 := by
      by_contra h; exact hne (if_neg h)
    have h3 : ((q.out : (Af E)ˣ) : Af E) ∈ hatO c := by
      by_contra h
      exact hne ((if_pos h2).trans (Set.indicator_of_notMem (s := {z : (Af E)ˣ | (z : Af E) ∈ hatO c}) h _))
    obtain ⟨_, ⟨a, rfl⟩, u, hu, hau⟩ := Subgroup.mem_sup.1 ((QuotientGroup.eq_one_iff _).1 h2)
    have h4 : P a * y⁻¹ = q.out * u⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_right_comm, hau, mul_inv_cancel_comm]
    have h5 : (a : E) ∈ lattice c y := by
      show ((P a * y⁻¹ : (Af E)ˣ) : Af E) ∈ hatO c
      rw [h4]
      exact mul_mem h3 hu.2
    let q' : modUnits (lattice c y) := ⟨Quotient.mk _ (a : E), a, h5, a.ne_zero, rfl⟩
    obtain ⟨v, hv⟩ : (unitRel (E := E)).r a q'.1.out := Quotient.exact (Quotient.out_eq _).symm
    have h6 : A q' = Units.map (algebraMap (OF E) E).toMonoidHom v * a := Units.ext hv
    have h7 : P (Units.map (algebraMap (OF E) E).toMonoidHom v) ∈ hatOUnits c :=
      ⟨algebraMap_mem_hatO (algebraMap_mem_orderC c _), algebraMap_mem_hatO (algebraMap_mem_orderC c (v⁻¹ : (OF E)ˣ))⟩
    refine hq ⟨q', ?_⟩
    rw [← q.out_eq]
    show QuotientGroup.mk (P (A q') * y⁻¹) = _
    rw [h6, map_mul, mul_assoc, h4, QuotientGroup.mk_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 h7,
      (QuotientGroup.eq_one_iff _).2 (inv_mem hu), one_mul, mul_one]
end GlobalTheory.CMVal.LatEnt
