-- Prove2me | solution 1 for GlobalTheory.TameQuot.exists_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:18.594301+00:00
-- url     : https://prove2.me/submissions/b8c789a6-7cd0-4082-a868-75937599643e

import Mathlib
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_87.hex_94.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeilDeligneParamMonodromyEqZeroIff
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_c7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationPowApplyDivSubOneLt
import Definitions.hex_9c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowCardEq
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Theorems.hex_96.hex_d6.Thm_GlobalTheory_TameQuot_exists_hom_of_cocycle
import Theorems.hex_54.hex_3f.Thm_GlobalTheory_TameQuot_isProGen_iff_isUnit
import Theorems.hex_a2.hex_55.Thm_GlobalTheory_TameQuot_closure_frob_sup_Ine
import Theorems.hex_04.hex_92.Thm_GlobalTheory_TameQuot_exists_degMod
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_TameQuot_eq_one_iff_mem_ineKer
import Theorems.hex_d2.hex_f9.Thm_GlobalTheory_TameQuot_mem_ineKer_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_fd.hex_52.Thm_GlobalTheory_WeilDeligne_toZModPow_kummer_eq_iff
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_fd.hex_e8.Thm_ReciprocityTheory_Gal_cycZ_of_isFrob
import Theorems.hex_2f.hex_31.Thm_ReciprocityTheory_Gal_isOpen_setOf_apply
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.TameQuot
open GlobalTheory GlobalTheory.TameQuot
open GlobalTheory.WeilDeligne
namespace GlobalTheory.TameQuot
theorem _root_.solution {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω]
    {l : ℕ} [Fact l.Prime] {A : ValuationSubring Ω} {v : HeightOneSpectrum (𝓞 F)}
    (hA : IsPlaceOver A v) (hl : ((l : ℕ) : 𝓞 F) ∉ v.asIdeal) {φ γ : Dec (F := F) A} (hφ : IsFrob A (normV v) (φ : G F Ω))
    (hγ : IsProGen F A l (γ : G F Ω)) {H : Type} [Group H] [Finite H] {a c : H} {k : ℕ}
    (hc : c ^ l ^ k = 1) (hac : a * c * a⁻¹ = c ^ normV v) :
    ∃ f : Dec (F := F) A →* H, IsOpen (f.ker : Set (Dec (F := F) A)) ∧
      (∀ σ : Dec (F := F) A, (σ : G F Ω) ∈ ineKer F A l → f σ = 1) ∧ f φ = a ∧ f γ = c := by
  have hlp : l.Prime := Fact.out
  have : IsGalois F Ω := IsAlgClosure.isGalois F Ω
  obtain ⟨tc, ts⟩ := isTameChar_tameL hA hl
  have hg := isProGen_iff_isUnit F Ω l A _ tc ts (eq_one_iff_mem_ineKer F Ω l A v hA hl _ tc ts)
  have hd := closure_frob_sup_Ine F Ω A v hA
  have hJ := mem_ineKer_iff hA hl
  have hN : 0 < l ^ k := pow_pos hlp.pos k
  have : NeZero (l ^ k) := ⟨hN.ne'⟩
  obtain ⟨u, hu⟩ := (hg ⟨γ.1, hγ.1⟩).1 hγ
  change _ = kummer l (unifUnit v) γ.1 at hu
  let κ : Dec (F := F) A → ZMod (l ^ k) := fun g =>
    PadicInt.toZModPow k ((↑u⁻¹ : ℤ_[l]) * kummer l (unifUnit v) g.1)
  let χ : Dec (F := F) A →* (ZMod (l ^ k))ˣ := (cycMod F Ω l k).comp (Dec (F := F) A).subtype
  have hχ : ∀ g, (χ g : ZMod (l ^ k)) = PadicInt.toZModPow k (cycZ F Ω l g.1 : ℤ_[l]ˣ) :=
    fun _ => rfl
  have hκ : ∀ g h, κ (g * h) = κ g + (χ g : ZMod (l ^ k)) * κ h := fun g h => by
    simp only [κ, hχ, Subgroup.coe_mul, kummer_mul, ← map_mul, ← map_add]
    congr 1; ring
  have ho : IsOpen {g : Dec (F := F) A | κ g = 0} := by
    have e : {g : Dec (F := F) A | κ g = 0} = Subtype.val ⁻¹'
        {σ : G F Ω | σ (rootOf Ω l (unifUnit v : F) k) = rootOf Ω l (unifUnit v : F) k} := by
      ext g
      have := toZModPow_kummer_eq_iff l (unifUnit v) g.1 1 k
      rw [kummer_one, map_zero] at this
      simp only [κ, map_mul, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [((Units.isUnit u⁻¹).map (PadicInt.toZModPow k)).mul_right_eq_zero]
      exact this
    rw [e]
    exact (isOpen_setOf_apply (F := F) _ (fun t => t = _)).preimage continuous_subtype_val
  obtain ⟨M, hM, h1, h2, h3⟩ : ∃ M : ℕ, 0 < M ∧ κ (φ ^ M) = 0 ∧ a ^ M = 1 ∧ χ φ ^ M = 1 := by
    set x := rootOf Ω l (unifUnit v : F) k
    have hs : IsOpen ((MulAction.stabilizer (G F Ω) x : Subgroup (G F Ω)) : Set (G F Ω)) :=
      isOpen_setOf_apply (F := F) x (fun t => t = x)
    have := Subgroup.quotient_finite_of_isOpen _ hs
    obtain ⟨m, hm, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (Subgroup.index_ne_zero_of_finite (H := MulAction.stabilizer (G F Ω) x)) φ.1
    refine ⟨m * (orderOf a * orderOf (χ φ)), Nat.mul_pos hm (Nat.mul_pos (orderOf_pos _)
      (orderOf_pos _)), ?_, ?_, ?_⟩
    · have := (toZModPow_kummer_eq_iff l (unifUnit v) _ 1 k).2
        (pow_mem h (orderOf a * orderOf (χ φ)))
      rw [kummer_one, map_zero, ← pow_mul] at this
      simp only [κ, map_mul, Subgroup.coe_pow, this, mul_zero]
    · exact orderOf_dvd_iff_pow_eq_one.1 ((dvd_mul_right _ _).mul_left _)
    · exact orderOf_dvd_iff_pow_eq_one.1 ((dvd_mul_left _ _).mul_left _)
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨d, hdo, hdI, hdφ⟩ := exists_degMod F Ω A v hA hd M hM
  have hdχ : ∀ g, χ g = χ φ ^ (d g).toAdd.val := by
    have hp : ∀ s t : ZMod M, χ φ ^ (s + t).val = χ φ ^ s.val * χ φ ^ t.val := fun s t => by
      rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ h3]
    let ψ : Multiplicative (ZMod M) →* (ZMod (l ^ k))ˣ :=
      MonoidHom.mk' (fun s => χ φ ^ s.toAdd.val) fun s t => hp _ _
    have c1 : Continuous d := by
      refine continuous_of_continuousAt_one d ?_
      rw [ContinuousAt, map_one, nhds_discrete (Multiplicative (ZMod M)), Filter.tendsto_pure]
      exact hdo.mem_nhds d.ker.one_mem
    have c2 : IsClosed ((χ.eqLocus (ψ.comp d) : Subgroup _) : Set (Dec (F := F) A)) := by
      have e : ((χ.eqLocus (ψ.comp d) : Subgroup _) : Set (Dec (F := F) A)) =
          {g | (χ g : ZMod (l ^ k)) = (ψ (d g) : ZMod (l ^ k))} := Set.ext fun g => Units.ext_iff
      rw [e]
      exact isClosed_eq ((continuous_cycMod l k).comp continuous_subtype_val)
        ((continuous_of_discreteTopology (f := fun s => (ψ s : ZMod (l ^ k)))).comp c1)
    have h4 : ⊤ ≤ χ.eqLocus (ψ.comp d) := by
      rw [← hd φ hφ]
      refine Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.zpowers_le.2 ?_)
        fun σ hσ => ?_) c2
      · change χ φ = χ φ ^ (d φ).toAdd.val
        rw [hdφ φ hφ, toAdd_ofAdd, ← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ h3, pow_one]
      · change χ σ = ψ (d σ)
        rw [hdI σ hσ, map_one]
        exact Units.ext (by rw [hχ, cycZ_of_mem_Ine hA hl (σ := σ.1) hσ]; simp)
    exact fun g => h4 (Subgroup.mem_top g)
  obtain ⟨f, hf1, hf2⟩ := exists_hom_of_cocycle _ H (l ^ k) M (normV v) hN hM κ χ d φ a c hκ (hdφ φ hφ)
    (by rw [hχ, cycZ_of_isFrob hl hA hφ, map_natCast]) h1
    (fun g hg => by rw [hdχ g, hg]; simp) hc h2 hac
  refine ⟨f, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun σ hσ => ?_, hf1, ?_⟩
  · have h0 : κ 1 = 0 := by simp [κ]
    filter_upwards [hdo.mem_nhds d.ker.one_mem, ho.mem_nhds h0] with g h5 h6
    change f g = 1
    rw [hf2 g h5, h6]; simp
  · rw [hf2 σ (hdI σ ((hJ _).1 hσ).1)]
    simp [κ, ((hJ _).1 hσ).2]
  · rw [hf2 γ (hdI γ hγ.1)]
    simp only [κ, ← hu, Units.inv_mul, map_one]
    rw [← Nat.cast_one, ZMod.val_natCast, ← pow_eq_pow_mod _ hc, pow_one]
end GlobalTheory.TameQuot
