-- Prove2me | solution 1 for GlobalTheory.CMVal.Euler.hasSum_euler
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:35:40.704202+00:00
-- url     : https://prove2.me/submissions/fdabbe2a-76cd-42aa-a943-89d226a95a16

import Mathlib
import Definitions.hex_18.hex_06.Def_Formalism_PairingDivisors_StatementA
import Definitions.hex_cc.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsFinSetSplitPlacesCoprimeConductor
import Definitions.hex_92.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CountableIdealSummableAbsNormRpow
import Definitions.hex_0a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallLocInShift
import Definitions.hex_61.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitsInCMFieldTwoPrimesDegreeOneStatement
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompletedOrderOfLocalCongruenceSplitStatement
import Definitions.hex_36.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCosetsUnitIdelesCompletedOrderStatement
import Definitions.hex_5f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealSectionIntegralFiniteIdeleUpToUnitsStatement
import Definitions.hex_a7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalUnitRepresentativesSplitPrimeStatement
import Definitions.hex_6c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformiserSplitPlaceCmOrderNonunitStatement
import Definitions.hex_6c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitPlaceUniformiserIdeleStatement
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharUnramifiedInverseSplitPairStatement
import Definitions.hex_64.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConductorTimesSplitPrimesExponentsStatement
import Definitions.hex_95.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSumIntegralIdelesEulerProduct
import Theorems.hex_ea.hex_d3.Thm_GlobalTheory_CMVal_Euler_summable_intI
import Theorems.hex_0a.hex_f7.Thm_GlobalTheory_CMVal_Euler_FS_union
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_CMVal_Euler_FS_ram
import Theorems.hex_0d.hex_50.Thm_GlobalTheory_CMVal_Euler_FS_unr
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_06.hex_fe.Thm_Formalism_L2_Host_HChar_unrAt_iff
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e3.hex_24.Thm_GlobalTheory_CMVal_Euler_LocIn_inv
import Theorems.hex_6d.hex_78.Thm_GlobalTheory_CMVal_Euler_LocIn_mul
import Theorems.hex_c3.hex_e1.Thm_GlobalTheory_CMVal_Euler_MS_subset
import Theorems.hex_a2.hex_9b.Thm_GlobalTheory_CMVal_Euler_hasSum_classes
import Theorems.hex_bf.hex_09.Thm_GlobalTheory_CMVal_Euler_locIn_of_mem_hatO
import Theorems.hex_fc.hex_05.Thm_GlobalTheory_CMVal_Euler_mem_aboveF
import Theorems.hex_a4.hex_d7.Thm_GlobalTheory_CMVal_Euler_not_over
import Theorems.hex_47.hex_42.Thm_GlobalTheory_CMVal_Euler_omega_unit
import Theorems.hex_a3.hex_9b.Thm_GlobalTheory_CMVal_Euler_over_under
import Theorems.hex_61.hex_7a.Thm_GlobalTheory_CMVal_Euler_stable_MS
import Theorems.hex_b8.hex_03.Thm_GlobalTheory_CMVal_Euler_summable_mono
import Theorems.hex_95.hex_38.Thm_GlobalTheory_CMVal_Euler_tendsto_tsum_one
import Theorems.hex_ec.hex_33.Thm_GlobalTheory_CMVal_ExpAt_not_unrAt
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_CMVal_OrderUnits_finPart_eq_one
import Theorems.hex_56.hex_a2.Thm_GlobalTheory_CMVal_OrderUnits_val_eq_one
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3c.hex_27.Thm_GlobalTheory_CMVal_expAt_zero_iff
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_de.hex_74.Thm_GlobalTheory_T_conductorTimesSplitPrimes_exponents
import Theorems.hex_bd.hex_97.Thm_GlobalTheory_T_heckeChar_unramified_inverse_split_pair
import Theorems.hex_5d.hex_de.Thm_GlobalTheory_T_mem_completedOrder_of_local_congruence_split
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField IsDedekindDomain GlobalTheory.CMVal Filter Topology
open GlobalTheory GlobalTheory.CMVal GlobalTheory.CMVal.Euler
variable {E : Type} [Field E] [NumberField E]
open Classical
namespace GlobalTheory.CMVal.Euler
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (I : Type) [Fintype I] (φ : I → E →+* ℂ), IsCMType φ → ∀ (s : ℕ) (κ : I → ℕ) (𝔣 : Ideal (OF E)) (Q : Finset (HeightOneSpectrum (OF E))) (χ : HChar E) (Pq : HeightOneSpectrum (OF E) → HeightOneSpectrum (𝓞 E)) (S L : ℂ), UnramFin E → IsBaseCond 𝔣 → IsFinSetSplitPlacesCoprimeConductor 𝔣 Q → IsValChar φ s κ 𝔣 Q χ → (∀ q ∈ Q, Over (Pq q) q) → 1 < S.re → HasProd (eulerFactor χ S) L → open Classical in HasSum (fun z : {z : (Af E)ˣ ⧸ hatOUnits (condQ 𝔣 Q) // ∃ y : (Af E)ˣ, (QuotientGroup.mk y : (Af E)ˣ ⧸ hatOUnits (condQ 𝔣 Q)) = z ∧ (y : Af E) ∈ hatO (condQ 𝔣 Q)} => (finPart χ z.1.out : ℂ) * ((modF z.1.out : ℝ) : ℂ) ^ S) (L * ∏ q ∈ Q.filter (fun q => UnrAt χ (Pq q)), ((1 - (val χ (Pq q) : ℂ) * (Ideal.absNorm q.asIdeal : ℂ) ^ (-S)) * (1 - (val χ (Pq q) : ℂ)⁻¹ * (Ideal.absNorm q.asIdeal : ℂ) ^ (-S)) + ((Ideal.absNorm q.asIdeal : ℂ) - 1) * ((Ideal.absNorm q.asIdeal : ℂ) ^ (-S)) ^ 2)) := by
  intro E _ _ _ I _ φ hφ s κ 𝔣 Q χ Pq S L hE h𝔣 hQ hχ hPq hS hL
  obtain ⟨hc0, hsp, hdv, hnQ, hnQ', hfin⟩ := GlobalTheory.T.conductorTimesSplitPrimes_exponents E 𝔣 Q h𝔣 hQ
  set c := condQ 𝔣 Q with hc
  have hu := hχ.1
  have hF := hχ.2.1
  have hS0 : 0 < S.re := by linarith
  have hω : ∀ u ∈ hatOUnits c, omega χ S u = 1 := fun u hu => by
    rw [omega_unit _ _ (OrderUnits.val_eq_one hu),
      OrderUnits.finPart_eq_one E I φ hφ s κ 𝔣 Q χ hE h𝔣 hQ hχ u hu, Units.val_one]
  have hB := summable_intI hc0 hu hS
  have hm : ∀ v, expIn c v ≤ expIn c v := fun _ => le_rfl
  let e : HeightOneSpectrum (OF E) → ℂ := fun v => if v ∈ Q.filter (fun q => UnrAt χ (Pq q)) then eFactor χ S v (Pq v) else 1

  have hstep : ∀ v, expIn c v ≠ 0 → ∀ T : Finset (HeightOneSpectrum (𝓞 E)), (∀ w ∈ T, ¬ Over w v) →
      FS c χ S (expIn c) T = e v * (∏ w ∈ fib v, eulerFactor χ S w) * FS c χ S (expIn c) (fib v ∪ T) := by
    intro v hv T hT
    have hs := hsp v (hdv v hv)
    by_cases hvQ : v ∈ Q
    · have hl : ∀ w, Over w v → LevelLe χ w 1 := fun w hw => (hχ.2.2.2 v w hw).1 hvQ
      by_cases hU : UnrAt χ (Pq v)
      · rw [FS_unr hω hB hu hS0 hm hF T hs (hnQ v hvQ) hT (hPq v hvQ) hU hl]
        simp [e, hvQ, hU]
      · rw [FS_ram hω hB hm hF T hs (k := 0) (hnQ v hvQ) hT (hPq v hvQ) (fun h => hU ((χ.unrAt_iff _).2 h)) fun w hw h => hU ?_]
        · simp [e, hU]
        · by_cases a : w = Pq v
          · exact a ▸ h
          · exact (GlobalTheory.T.heckeChar_unramified_inverse_split_pair E χ v w (Pq v) hF hs hw (hPq v hvQ) a (hl _ (hPq v hvQ)) h).1
    · have hl : ∀ w, Over w v → ExpAt χ w (expIn c v) := fun w hw => by
        rw [hnQ' v hvQ]; exact (hχ.2.2.2 v w hw).2 hvQ
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hv
      obtain ⟨P, -, -, hP, -⟩ := id hs
      rw [FS_ram hω hB hm hF T hs hk hT hP (fun h => by have := (hl P hP k).1 h; omega) fun w hw => (hl w hw).not_unrAt hv]
      simp [e, hvQ]

  have hV : ∀ V : Finset (HeightOneSpectrum (OF E)), (∀ v ∈ V, expIn c v ≠ 0) →
      FS c χ S (expIn c) ∅ = (∏ v ∈ V, e v) * (∏ w ∈ V.biUnion fib, eulerFactor χ S w) *
        FS c χ S (expIn c) (V.biUnion fib) := by
    intro V
    induction V using Finset.induction_on with
    | empty => simp
    | insert v V hv ih =>
      intro h
      have hT : ∀ w ∈ V.biUnion fib, ¬ Over w v := fun w hw => by
        obtain ⟨v', h1, h2⟩ := Finset.mem_biUnion.1 hw
        exact not_over ((mem_aboveF w v').1 h2) fun a => hv (a ▸ h1)
      rw [ih fun v' hv' => h v' (Finset.mem_insert_of_mem hv'), hstep v (h v (Finset.mem_insert_self _ _)) _ hT,
        Finset.biUnion_insert, Finset.prod_insert hv,
        Finset.prod_union (Finset.disjoint_right.2 fun w hw hw' => hT w hw ((mem_aboveF w v).1 hw'))]
      ring
  have he : ∏ v ∈ hfin.toFinset, e v = ∏ q ∈ Q.filter (fun q => UnrAt χ (Pq q)), eFactor χ S q (Pq q) := by
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.2]
    intro v hv
    rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, hnQ v (Finset.mem_filter.1 hv).1]
    exact one_ne_zero
  have h0 := hV hfin.toFinset fun v hv => hfin.mem_toFinset.1 hv
  rw [he] at h0
  set T₀ := hfin.toFinset.biUnion fib with hT₀
  set e₀ := ∏ q ∈ Q.filter (fun q => UnrAt χ (Pq q)), eFactor χ S q (Pq q) with he₀

  have h1 : ∀ T, T₀ ⊆ T → FS c χ S (expIn c) ∅ = (∏ w ∈ T, eulerFactor χ S w) * e₀ * FS c χ S (expIn c) T := by
    intro T hT
    rw [h0, FS_union hω hB hu hS0 hm T₀ (T \ T₀), Finset.sdiff_union_of_subset hT, ← Finset.prod_sdiff hT]
    · ring
    intro w hw
    have hw' := (Finset.mem_sdiff.1 hw).2
    have h2 : expIn c (w.under (OF E)) = 0 := by
      by_contra a
      exact hw' (Finset.mem_biUnion.2 ⟨_, hfin.mem_toFinset.2 a, (mem_aboveF _ _).2 (over_under w)⟩)
    have h3 : w.under (OF E) ∉ Q := fun a => by rw [hnQ _ a] at h2; exact one_ne_zero h2
    refine ⟨h2, hw', (expAt_zero_iff χ w).1 ?_⟩
    rw [← h2, hnQ' _ h3]
    exact (hχ.2.2.2 _ w (over_under w)).2 h3

  have hO : ∀ z : Af E, z ∈ hatO c ↔ ∀ v, LocIn (expIn c v) v z :=
    fun z => ⟨locIn_of_mem_hatO, GlobalTheory.T.mem_completedOrder_of_local_congruence_split E c hc0 hsp z⟩
  have h2 : Tendsto (fun T => FS c χ S (expIn c) T) atTop (𝓝 1) := by
    refine tendsto_tsum_one hω hB atTop _ (MS_subset _) (fun y hy T => ⟨(hO _).1 hy.1, fun w _ => OrderUnits.val_eq_one hy w⟩)
      fun y hy => ?_
    by_cases a : ∀ w, Valued.v ((y : Af E) w) = 1
    · exact Eventually.of_forall fun T hT => hy ⟨(hO _).2 hT.1, (hO _).2 fun v => (hT.1 v).inv fun w _ => a w⟩
    · obtain ⟨w, hw⟩ := not_forall.1 a
      filter_upwards [eventually_ge_atTop {w}] with T hT hy'
      exact hw (hy'.2 w (hT (Finset.mem_singleton_self w)))
  have h3 : FS c χ S (expIn c) ∅ = L * e₀ := by
    have h4 : Tendsto (fun T => (∏ w ∈ T, eulerFactor χ S w) * e₀ * FS c χ S (expIn c) T) atTop (𝓝 (L * e₀ * 1)) :=
      (Tendsto.mul_const e₀ hL).mul h2
    rw [mul_one] at h4
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h4
    filter_upwards [eventually_ge_atTop T₀] with T hT using h1 T hT
  have h5 := hasSum_classes (stable_MS hm ∅) (summable_mono hB (MS_subset _ _))
  have h6 : MS (expIn c) ∅ = {y : (Af E)ˣ | (y : Af E) ∈ hatO c} := by
    ext y
    simp [MS, hO]
  unfold FS at h3
  rw [h3, h6] at h5
  exact h5
end GlobalTheory.CMVal.Euler
