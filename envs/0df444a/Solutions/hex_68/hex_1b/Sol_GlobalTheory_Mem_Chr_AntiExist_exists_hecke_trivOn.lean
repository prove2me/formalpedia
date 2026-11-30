-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.AntiExist.exists_hecke_trivOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:31:00.392281+00:00
-- url     : https://prove2.me/submissions/2f8f2236-e2c2-4895-af6e-8e3fbc0713be

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_1f.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousInfIdele
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_51.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameLocOfResidue
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfValuedEq
import Definitions.hex_ad.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfRoot
import Definitions.hex_73.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHeckeCharTrivOnRealSubfieldInfinityType
import Theorems.hex_21.hex_76.Thm_GlobalTheory_Mem_Chr_AntiExist_loc_mem
import Theorems.hex_1f.hex_b7.Thm_GlobalTheory_Mem_Chr_AntiExist_inf_mem
import Theorems.hex_15.hex_e7.Thm_GlobalTheory_Mem_Chr_AntiExist_val_atFin
import Theorems.hex_7b.hex_98.Thm_GlobalTheory_Mem_Chr_AntiExist_isUnitAt_of_residue
import Theorems.hex_1d.hex_46.Thm_GlobalTheory_Mem_Chr_AntiExist_exists_lift
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_Mem_Chr_AntiExist_conjPl_symm
import Theorems.hex_12.hex_29.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_loc
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_conj
import Theorems.hex_1c.hex_af.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_inf
import Theorems.hex_ff.hex_a3.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_upF
import Theorems.hex_59.hex_dd.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_locF
import Theorems.hex_fb.hex_7a.Thm_GlobalTheory_Mem_Chr_AntiExist_exists_anti
import Theorems.hex_81.hex_22.Thm_GlobalTheory_Mem_Chr_AntiExist_phase_div
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fd.hex_64.Thm_GlobalTheory_InfTypeLocal_infType_iff_local
import Theorems.hex_90.hex_e2.Thm_GlobalTheory_Mem_Chr_CMData_embedding_conj
import Theorems.hex_61.hex_8b.Thm_GlobalTheory_Mem_Chr_existsUnique_conjPl
import Theorems.hex_95.hex_82.Thm_GlobalTheory_Mem_Chr_exists_isConjI
import Theorems.hex_ff.hex_b6.Thm_GlobalTheory_Mem_Chr_exists_tameLoc_of_residue
import Theorems.hex_60.hex_f0.Thm_GlobalTheory_Mem_Chr_exists_unit_of_root
import Theorems.hex_e0.hex_0b.Thm_GlobalTheory_ModelChar_exists_modelChar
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Chr.AntiExist
variable {L : Type} [Field L] [NumberField L]
open Classical
namespace GlobalTheory.Mem.Chr.AntiExist
theorem _root_.solution : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (c : L ≃ₐ[F] L) (I : Type) [Fintype I] (φ : I → L →+* ℂ), CMData F c φ → ∀ (e : I → ℤ) (S : Finset (HeightOneSpectrum (𝓞 L))) (θ0 : ∀ v : HeightOneSpectrum (𝓞 L), (𝓞 L ⧸ v.asIdeal)ˣ →* ℂˣ), (∀ w ∈ S, ∀ w', ConjPl c.toRingEquiv w w' → w' ∉ S) → (∀ ζ : (𝓞 L)ˣ, (∃ m : ℕ, 0 < m ∧ ((ζ : 𝓞 L) : L) ^ m = 1) → (∏ i, φ i ((ζ : 𝓞 L) : L) ^ (-e i)) * ∏ w ∈ S, ((θ0 w (Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom ζ) : ℂˣ) : ℂ) = 1) → ∃ χ : HChar L, χ.IsUnitary ∧ χ.TrivOn F ∧ χ.HasInf φ (fun i => -2 * e i) ∧ (∀ v, χ.TameAt v) ∧ (∀ v, v ∉ S → (∀ w ∈ S, ¬ ConjPl c.toRingEquiv w v) → χ.UnrAt v) ∧ (∀ w ∈ S, ∀ (k : Lˣ) (y : 𝓞 L) (b : (𝓞 L ⧸ w.asIdeal)ˣ), (k : L) = (y : L) → (b : 𝓞 L ⧸ w.asIdeal) = Ideal.Quotient.mk w.asIdeal y → χ.locK w k = θ0 w b) ∧ (∀ w ∈ S, ∀ n : ℕ, ((∀ x, IsUnitAt w x → χ.loc w x ^ n = 1) ↔ θ0 w ^ n = 1) ∧ ∀ w', ConjPl c.toRingEquiv w w' → ((∀ x, IsUnitAt w' x → χ.loc w' x ^ n = 1) ↔ θ0 w ^ n = 1)) := by
  intro F L _ _ _ _ _ c I _ φ h e S θ0 hS hpar
  have hcc : ∀ x, c.toRingEquiv (c.toRingEquiv x) = x := conj_conj h
  obtain ⟨C, hC⟩ := exists_isConjI L c.toRingEquiv
  choose θ hθt hθr hθs using fun v => GlobalTheory.Mem.Chr.exists_tameLoc_of_residue L v (θ0 v)
  obtain ⟨ψ, hψ, hψu, hψi, hψS, hψN, hψd⟩ := GlobalTheory.ModelChar.exists_modelChar L I φ h.bij (fun i => -e i) S θ (fun v _ => hθt v)
  have h1 : ∀ k : Lˣ, (∃ m : ℕ, 0 < m ∧ (k : L) ^ m = 1) → ψ (diagUnits L k) = 1 := by
    intro k hr
    obtain ⟨ζ, rfl⟩ := exists_unit_of_root k hr
    obtain ⟨m, hm, hpow⟩ := hr
    have hkv : ((Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L) ζ : Lˣ) : L) = ((ζ : 𝓞 L) : L) := rfl
    apply Units.ext
    rw [hψd, Units.val_mul, Units.coe_prod, (GlobalTheory.InfTypeLocal.infType_iff_local L I φ h.bij ψ hψ _).2 hψi, Units.val_one,
      ← hpar ζ ⟨m, hm, hpow⟩]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hn : ‖φ i ((Units.map (algebraMap (𝓞 L) L : 𝓞 L →* L) ζ : Lˣ) : L)‖ = 1 :=
        Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hpow, map_one]) hm.ne'
      rw [hn, Complex.ofReal_one, div_one, hkv]
    · refine Finset.prod_congr rfl fun w _ => ?_
      rw [hθr w _ (ζ : 𝓞 L) (Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom ζ) rfl rfl]
  obtain ⟨χ, hχu, hχ⟩ := exists_anti h hC ψ hψ hψu h1
  have hfix : ∀ z, C z = z → χ.1 z = 1 := fun z hz => by
    rw [hχ z (by rw [hz, div_self']; exact one_mem _), hz, div_self', map_one]
  have hloc : ∀ v v' x x', C (localIdele L v x) = localIdele L v' x' → IsUnitAt v x → IsUnitAt v' x' →
      χ.loc v x = ψ (localIdele L v x) / ψ (localIdele L v' x') := fun v v' x x' hx h1 h2 => by
    show χ.1 (localIdele L v x) = _
    rw [hχ _ (by rw [hx]; exact div_mem (loc_mem h1) (loc_mem h2)), hx, map_div]
  have htame : ∀ v x, IsUnitAt v x → Valued.v ((x : v.adicCompletion L) - 1) ≤ WithZero.exp (-1 : ℤ) →
      ψ (localIdele L v x) = 1 := fun v x h1 h2 => by
    by_cases hv : v ∈ S
    · rw [hψS v hv, (hθt v).2 x h1 h2]
    · exact hψN v hv x
  have hw : ∀ w ∈ S, ∀ x, IsUnitAt w x → χ.loc w x = θ w x := fun w hwS x hx => by
    obtain ⟨w', hw', -⟩ := existsUnique_conjPl c.toRingEquiv w
    obtain ⟨x', e1, e2, -⟩ := conj_loc hC hw' x
    rw [hloc w w' x x' e1 hx (e2.trans hx), hψS w hwS, hψN w' (hS w hwS w' hw'), div_one]
  refine ⟨χ, hχu, ⟨fun v k => ?_, fun w k => ?_⟩, ?_, fun v x hx hx1 => ?_, fun v hv hv' x hx => ?_,
    fun w hwS k y b hk hb => ?_, fun w hwS n => ⟨⟨fun H => ?_, fun H x hx => ?_⟩,
      fun w' hw' => ⟨fun H => ?_, fun H x hx => ?_⟩⟩⟩
  · rw [← hfix _ (conj_locF h hC v k)]
    unfold HChar.resFin locF
    rw [MonoidHom.finset_prod_apply, map_prod]
    rfl
  · unfold HChar.resInf
    rw [MonoidHom.finset_prod_apply]
    refine Finset.prod_eq_one fun w' _ => hfix (infIdele L w' (atInf w' (upF F k))) ?_
    rw [conj_inf h hC, conj_upF]
  · refine (GlobalTheory.InfTypeLocal.infType_iff_local L I φ h.bij χ.1 χ.2.1 _).2 fun i k => ?_
    rw [hχ _ (by rw [conj_inf h hC]; exact div_mem (inf_mem _ _) (inf_mem _ _)), conj_inf h hC, ← map_div, ← map_div,
      hψi, Units.val_div_eq_div_val, map_div₀]
    have e1 : φ i ((Units.map (MonoidHomClass.toMonoidHom c.toRingEquiv) k : Lˣ) : L) = (starRingEnd ℂ) (φ i k) :=
      h.embedding_conj (φ i) k
    rw [e1]
    exact phase_div _ (by simp) _
  · obtain ⟨v', hv', -⟩ := existsUnique_conjPl c.toRingEquiv v
    obtain ⟨x', e1, e2, e3⟩ := conj_loc hC hv' x
    have hx2 : Valued.v ((x : v.adicCompletion L) - 1) ≤ WithZero.exp (-1 : ℤ) := by simpa using hx1
    rw [hloc v v' x x' e1 hx (e2.trans hx), htame v x hx hx2, htame v' x' (e2.trans hx) (e3.trans_le hx2), div_one]
  · obtain ⟨v', hc', -⟩ := existsUnique_conjPl c.toRingEquiv v
    obtain ⟨x', e1, e2, -⟩ := conj_loc hC hc' x
    rw [hloc v v' x x' e1 hx (e2.trans hx), hψN v hv, hψN v' (fun hS' => hv' v' hS' (conjPl_symm hcc hc')), div_one]
  · exact (hw w hwS _ (isUnitAt_of_residue hk hb)).trans (hθr w k y b hk hb)
  · ext1 b
    obtain ⟨k, y, hk, hb⟩ := exists_lift b
    have := H _ (isUnitAt_of_residue hk hb)
    rwa [hw w hwS _ (isUnitAt_of_residue hk hb), hθr w k y b hk hb] at this
  · obtain ⟨b, hb⟩ := hθs w x hx
    rw [hw w hwS x hx, hb]
    exact DFunLike.congr_fun H b
  · ext1 b
    obtain ⟨k, y, hk, hb⟩ := exists_lift b
    have hu := isUnitAt_of_residue hk hb
    have hu' : IsUnitAt w' (atFin w' (Units.map (MonoidHomClass.toMonoidHom c.toRingEquiv) k)) := by
      unfold IsUnitAt at hu ⊢
      rw [val_atFin] at hu ⊢
      exact (hw' k).trans hu
    have e1 := hC.loc w' w (conjPl_symm hcc hw') (Units.map (MonoidHomClass.toMonoidHom c.toRingEquiv) k)
    rw [show Units.map (MonoidHomClass.toMonoidHom c.toRingEquiv) (Units.map (MonoidHomClass.toMonoidHom c.toRingEquiv) k) = k
      from Units.ext (hcc k)] at e1
    have := H _ hu'
    rwa [hloc w' w _ _ e1 hu' hu, hψN w' (hS w hwS w' hw'), hψS w hwS, hθr w k y b hk hb, one_div, inv_pow,
      inv_eq_one] at this
  · obtain ⟨x', e1, e2, -⟩ := conj_loc hC (conjPl_symm hcc hw') x
    obtain ⟨b, hb⟩ := hθs w x' (e2.trans hx)
    rw [hloc w' w x x' e1 hx (e2.trans hx), hψN w' (hS w hwS w' hw'), hψS w hwS, hb, one_div, inv_pow, inv_eq_one]
    exact DFunLike.congr_fun H b
end GlobalTheory.Mem.Chr.AntiExist
