-- Prove2me | solution 1 for GlobalTheory.GalChar.hostHeckeFrame_tame_galois_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:49:50.639791+00:00
-- url     : https://prove2.me/submissions/da9f98ad-3c74-4cc8-a4b9-2851bc19fed7

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
import Theorems.hex_59.hex_9a.Thm_GlobalTheory_GalChar_block_loc
import Theorems.hex_5f.hex_ed.Thm_GlobalTheory_GalChar_exists_unit
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_GalChar_exists_ine
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_GalChar_notMem_of_ne
import Theorems.hex_3f.hex_05.Thm_GlobalTheory_GalChar_exists_isAlgPos_mu0
import Theorems.hex_b9.hex_5c.Thm_GlobalTheory_GalChar_range_eq_rootsOfUnity
import Theorems.hex_fa.hex_e1.Thm_GlobalTheory_GalChar_mu0_loc_eq_inv_om_pow_of_div_of_absNorm_eq
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b4.hex_f9.Thm_Formalism_L2_Host_PiBar_overP
import Theorems.hex_56.hex_49.Thm_Formalism_L2_Host_isUnitAt_nat
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_a9.Thm_GlobalTheory_HeckeGal_IsGlobalArtin_exists_isLAdicOf
import Theorems.hex_df.hex_13.Thm_GlobalTheory_HeckeGal_IsLAdicOf_loc_away
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9d.hex_2b.Thm_GlobalTheory_Mem_Chr_PiBar_overP
import Theorems.hex_ee.hex_e1.Thm_GlobalTheory_Mem_Chr_isUnitAt_nat
import Theorems.hex_9e.hex_26.Thm_GlobalTheory_Mem_Chr_splitsC_main
import Theorems.hex_13.hex_ee.Thm_GlobalTheory_Mem_WildChar_orders_on_units
import Theorems.hex_c7.hex_eb.Thm_GlobalTheory_TameGenPowers_mem_zpowers_of_tameGen
import Theorems.hex_e0.hex_84.Thm_GlobalTheory_exists_generator_sq_eq_of_sq_mem_zpowers
import Theorems.hex_06.hex_21.Thm_GlobalTheory_nonempty_padicAlgCl_ringEquiv_complex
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
  {e : Fin R.m → R.Psi → ℚ} (C : GlobalTheory.Mem.Chr.HFrame H e) {art : Ideles H.E →* Gab H.E Ω}
variable [IsAlgClosure H.E Ω]
namespace GlobalTheory.GalChar
theorem _root_.solution (ha : IsGlobalArtin art) (he : ∀ j τ, ∃ z : ℤ, e j τ = z)
    (hg : ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E) : TameInertiaGeneratorCharacterSpec H C art := by
  intro k w hw A hA tg htg teich hinj
  haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
  have hwg := C.P.overP hw
  have hN := (GlobalTheory.Mem.Chr.splitsC_main R H _ (H.g_prime k) (hg k) w hwg).1
  obtain ⟨x, hx, ex⟩ := exists_unit ha hA htg.1
  obtain ⟨a, hxa⟩ := mu0_loc_eq_inv_om_pow_of_div_of_absNorm_eq C hw hN hx

  have hsq : ∀ b : (ZMod (H.g k))ˣ, b ^ 2 ∈ Subgroup.zpowers (a ^ 2) := by
    intro b
    haveI : Fact H.pde.Prime := ⟨H.pde_prime⟩
    obtain ⟨ι⟩ := GlobalTheory.nonempty_padicAlgCl_ringEquiv_complex H.pde
    have hm := R.two_le_m
    let j0 : Fin R.m := ⟨0, by omega⟩
    obtain ⟨n, hn⟩ := exists_isAlgPos_mu0 C he j0
    obtain ⟨r, hr, hL⟩ := ha.exists_isLAdicOf ι hn
    have hv : ((H.pde : ℕ) : 𝓞 H.E) ∉ w.asIdeal := notMem_of_ne (H.g_prime k) H.pde_prime (H.pde_ne_g k).1.symm hwg
    have hg1 : ((H.g k - 1 : ℕ) : 𝓞 H.E) ∉ w.asIdeal := fun h => by
      apply w.isPrime.ne_top
      rw [Ideal.eq_top_iff_one]
      have := w.asIdeal.sub_mem hwg h
      rwa [Nat.cast_sub (H.g_prime k).one_le, Nat.cast_one, sub_sub_cancel] at this
    have hcb := ZMod.val_coe_unit_coprime b
    have hb0 : (((b : ZMod (H.g k)).val : ℕ) : H.E) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      intro h
      rw [h, Nat.coprime_zero_left] at hcb
      exact (H.g_prime k).ne_one hcb
    have hy := isUnitAt_nat hwg hcb (x := Units.mk0 _ hb0) rfl
    have hyb : (C.mu0 j0).loc w (atFin w (Units.mk0 _ hb0)) = _ := (C.isMu0 j0).atg k w hw _ hcb (Units.mk0 _ hb0) rfl
    have hu' : ZMod.unitOfCoprime _ hcb = b := by
      ext
      rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
    rw [hu'] at hyb
    obtain ⟨σ, hσ, eσ⟩ := exists_ine ha hA hy
    obtain ⟨s, hs⟩ := GlobalTheory.TameGenPowers.mem_zpowers_of_tameGen H.E Ω w A hA tg htg (Qbar H.pde) r hr (H.g k - 1) hg1 (fun τ hτ => by
      obtain ⟨z, hz, ez⟩ := exists_unit ha hA hτ
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hL.loc_away (Or.inl hv) z τ ez, ← map_pow, ← Units.val_pow_eq_pow_val, ← hN,
        (GlobalTheory.Mem.WildChar.orders_on_units _ _ w).1 ((C.isMu0 j0).tame w) z hz]
      simp) σ hσ
    have h1 := congrArg (fun u : (Qbar H.pde)ˣ => ι (u : Qbar H.pde)) hs
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, hL.loc_away (Or.inl hv) _ _ ex, hL.loc_away (Or.inl hv) _ _ eσ,
      RingEquiv.apply_symm_apply, hxa j0, hyb] at h1
    rw [← Units.val_zpow_eq_zpow_val, Units.val_inj, inv_zpow, inv_inj] at h1
    refine ⟨s, C.W.gen k ?_⟩
    simp only [map_zpow, map_pow]
    exact h1
  obtain ⟨γ, hγ, hγa⟩ := GlobalTheory.exists_generator_sq_eq_of_sq_mem_zpowers (H.g k) (H.g_prime k) a hsq
  let tU : (ZMod (H.g k))ˣ →* ℂˣ := Units.map (teich.comp
    (algebraMap (ZMod (H.g k)) (Formalism.CyclotomicNorms.Fbar (H.g k)) : ZMod (H.g k) →* Formalism.CyclotomicNorms.Fbar (H.g k)))
  have htU : Function.Injective tU := fun y z h => by
    have hi := (algebraMap (ZMod (H.g k)) (Formalism.CyclotomicNorms.Fbar (H.g k))).injective
    exact Units.ext (hi (hinj _ _ ((map_ne_zero_iff _ hi).2 y.ne_zero) ((map_ne_zero_iff _ hi).2 z.ne_zero)
      (congrArg Units.val h)))
  have hr : (C.W.om k).range = tU.range :=
    (range_eq_rootsOfUnity _ (C.W.gen k)).trans (range_eq_rootsOfUnity _ htU).symm
  obtain ⟨γ', hγ'⟩ : C.W.om k γ ∈ tU.range := hr ▸ ⟨γ, rfl⟩
  refine ⟨γ', ?_, fun l _ hl O _ _ _ κ ι j ξ hξ n chi h => ?_⟩
  · rw [eq_top_iff]
    intro y _
    obtain ⟨z, hz⟩ : tU y ∈ (C.W.om k).range := hr.symm ▸ ⟨y, rfl⟩
    obtain ⟨n, rfl⟩ : z ∈ Subgroup.zpowers γ := hγ ▸ Subgroup.mem_top z
    refine ⟨n, htU ?_⟩
    rw [← hz, map_zpow, map_zpow, hγ']
  · have e1 := h.loc (Or.inl (notMem_of_ne (H.g_prime k) Fact.out hl.symm hwg)) ex
    rw [block_loc (C.isEta.unr w) hx, HChar.loc_mul, hξ x hx, mul_one, hxa j, pow_mul, ← map_pow, ← hγa, map_pow, ← hγ',
      ← pow_mul, ← map_pow, ← map_inv] at e1
    exact e1
end GlobalTheory.GalChar
