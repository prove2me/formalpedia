-- Prove2me | solution 1 for GlobalTheory.HeckeInhabitant.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:35.674188+00:00
-- url     : https://prove2.me/submissions/a3e1f211-6bd1-4b2b-827e-5c362039e1db

import Mathlib
import Definitions.hex_20.hex_9e.Def_Formalism_UnipotentAdelicQuotients_ThmBInHecke
import Definitions.hex_64.hex_07.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsPrimeIdemOfComp
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f9.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsNontrivialHeckeChar
import Theorems.hex_a2.hex_df.Thm_GlobalTheory_HeckeInhabitant_cA_base
import Theorems.hex_d0.hex_cc.Thm_GlobalTheory_HeckeInhabitant_cA_cont
import Theorems.hex_71.hex_f5.Thm_GlobalTheory_HeckeInhabitant_cA_int
import Theorems.hex_22.hex_cd.Thm_GlobalTheory_HeckeInhabitant_val_alg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_75.hex_32.Thm_GlobalTheory_PlaceIdem_mul_ap
import Theorems.hex_ce.hex_a0.Thm_GlobalTheory_exists_unitary_char_of_open_subgroup_and_hom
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
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective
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
open HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeInhabitant
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.HeckeInhabitant
theorem _root_.solution (σ : E →ₐ[F] E) {k : ℕ} (hk : ∀ u : (𝓞 E)ˣ, u ^ k = 1)
    {θ : AE F E →+* ℂ} {τ : E →+* ℂ} (hθc : Continuous θ) (hθ : ∀ x, θ (incA F E x) = τ x)
    {Φ : AE F E →+* FiniteAdeleRing (𝓞 E) E} (hΦc : Continuous Φ)
    (hι : ∀ x, Φ (incA F E x) = algebraMap E _ x)
    (hint : ∀ y, finPart F E y ∈ intAE F E ↔ ∀ P, Valued.v (Φ y P) ≤ 1) :
    ∃ χ : (AE F E)ˣ →* Circle, IsHeckeChar F E χ ∧ (∀ a : (AF F)ˣ, χ (idF F E a) = 1) ∧
      ∀ x : (AE F E)ˣ, finPart F E (x : AE F E) ∈ intAE F E → finPart F E ((x⁻¹ : (AE F E)ˣ) : AE F E) ∈ intAE F E →
        (χ x : ℂ) = (θ x / θ (cA σ x) / star (θ x / θ (cA σ x))) ^ k := by
  haveI : IsModuleTopology (AF F) (AE F E) := ⟨rfl⟩
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) _
  let S : Submonoid (AE F E) :=
    { carrier := {z | ∀ P, Valued.v (Φ z P) ≤ 1}
      one_mem' := fun P => by
        rw [RingHom.map_one]
        exact (map_one (Valued.v : Valuation (P.adicCompletion E) _)).le
      mul_mem' := fun {a b} ha hb P => by
        rw [RingHom.map_mul, GlobalTheory.PlaceIdem.mul_ap, map_mul]
        exact mul_le_one' (ha P) (hb P) }
  have hO : IsOpen {a : FiniteAdeleRing (𝓞 E) E | ∀ v, a v ∈ v.adicCompletionIntegers E} :=
    RestrictedProduct.isOpen_forall_mem fun v => Valued.isOpen_valuationSubring _
  have hS : IsOpen (S : Set (AE F E)) := hO.preimage hΦc
  let t : (AE F E)ˣ →* ℂˣ := Units.map θ.toMonoidHom
  let b : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom
  let ψ : (AE F E)ˣ →* ℂˣ := (t / b.comp t) ^ k
  have hψ : ∀ x, ((ψ x : ℂˣ) : ℂ) = (θ x / star (θ x)) ^ k := fun x => by
    change (((t x / b (t x)) ^ k : ℂˣ) : ℂ) = _
    rw [Units.val_pow_eq_pow_val, Units.val_div_eq_div_val]
    rfl
  have ht : Continuous t := Continuous.units_map _ hθc
  have hb : Continuous b := Continuous.units_map _ Complex.continuous_conj
  have hψc : Continuous ψ := (ht.div' (hb.comp ht)).pow k
  let α : Eˣ →* (AE F E)ˣ := Units.map (incA F E).toMonoidHom
  obtain ⟨ν, hν, hνu, hνU, hν1⟩ := GlobalTheory.exists_unitary_char_of_open_subgroup_and_hom (AE F E)ˣ Eˣ S.units
    (Submonoid.isOpen_units hS) α 1 ψ hψc
    (fun x => by
      have : θ x ≠ 0 := (t x).ne_zero
      rw [hψ, norm_pow, norm_div, norm_star, div_self (norm_ne_zero_iff.2 this), one_pow])
    (fun _ => by simp)
    (fun y hy => by
      obtain ⟨h1, h2⟩ := (Submonoid.mem_units_iff _ _).1 hy
      obtain ⟨p, hp⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E (y : E) (R := 𝓞 E) fun P => by
        rw [← val_alg, ← hι]; exact h1 P
      obtain ⟨q, hq⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one E ((y⁻¹ : Eˣ) : E) (R := 𝓞 E) fun P => by
        rw [← val_alg, ← hι]; exact h2 P
      have hpq : p * q = 1 := by
        apply FaithfulSMul.algebraMap_injective (𝓞 E) E
        rw [map_mul, hp, hq, map_one, Units.mul_inv]
      have h3 := congrArg (fun u : (𝓞 E)ˣ => τ (algebraMap (𝓞 E) E u)) (hk (Units.mkOfMulEqOne p q hpq))
      simp only [Units.val_pow_eq_pow_val, Units.val_mkOfMulEqOne, map_pow, hp, Units.val_one, map_one] at h3
      apply Units.ext
      rw [hψ]
      change (1 : ℂ) = (θ (incA F E y) / star (θ (incA F E y))) ^ k
      rw [hθ, div_pow, ← star_pow, h3, star_one, div_one])
  let C : (AE F E)ˣ →* (AE F E)ˣ := Units.map (cA σ).toMonoidHom
  have hC : Continuous C := Continuous.units_map _ (cA_cont σ)
  let μ : (AE F E)ˣ →* ℂˣ := ν.comp (MonoidHom.id _ / C)
  have hμ : ∀ x, μ x = ν (x / C x) := fun x => rfl
  have hμc : Continuous μ := hν.comp (continuous_id.div' hC)
  refine ⟨GlobalTheory.unitaryCharToCircle μ fun x => hνu _,
    ⟨Continuous.subtype_mk (Units.continuous_val.comp hμc) _, fun x => Circle.ext ?_⟩, fun a => Circle.ext ?_,
    fun x h1 h2 => ?_⟩
  · change ((ν (α x / C (α x)) : ℂˣ) : ℂ) = 1
    have : C (α x) = α (Units.map (σ : E →+* E).toMonoidHom x) := Units.ext rfl
    rw [this, ← map_div, hν1]
    rfl
  · change ((ν (idF F E a / C (idF F E a)) : ℂˣ) : ℂ) = 1
    have : C (idF F E a) = idF F E a := Units.ext (cA_base σ a)
    rw [this, div_self', map_one]
    rfl
  · change ((ν (x / C x) : ℂˣ) : ℂ) = _
    have m1 : x ∈ S.units := (Submonoid.mem_units_iff _ _).2 ⟨(hint _).1 h1, (hint _).1 h2⟩
    have m2 : C x ∈ S.units := (Submonoid.mem_units_iff _ _).2 ⟨(hint _).1 (cA_int σ _ h1), (hint _).1 (cA_int σ _ h2)⟩
    have e : θ ((x / C x : (AE F E)ˣ) : AE F E) = θ x / θ (cA σ x) := by
      change ((t (x / C x) : ℂˣ) : ℂ) = _
      rw [map_div, Units.val_div_eq_div_val]
      rfl
    rw [hνU _ (div_mem m1 m2), hψ, e]
end GlobalTheory.HeckeInhabitant
