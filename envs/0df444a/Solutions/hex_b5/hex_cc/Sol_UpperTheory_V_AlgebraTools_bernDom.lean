-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.bernDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:51:01.692881+00:00
-- url     : https://prove2.me/submissions/d5867d83-4140-425f-8ee7-d2015a8fe1ea

import Definitions.hex_5a.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HeckePairTop
import Definitions.hex_59.hex_62.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwLeviMul
import Definitions.hex_d3.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwFactBlock
import Definitions.hex_cf.hex_69.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwDomMul
import Definitions.hex_2b.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHkApply
import Definitions.hex_a0.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwHeckePairIwC
import Definitions.hex_96.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwMemIwC
import Definitions.hex_05.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_IwBernDom
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9c.hex_67.Thm_GlobalTheory_SmGL_val_diagT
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
import Theorems.hex_9f.hex_23.Thm_UpperTheory_V_AlgebraTools_domMul
import Theorems.hex_9a.hex_b1.Thm_UpperTheory_V_AlgebraTools_factBlock
import Theorems.hex_9a.hex_af.Thm_UpperTheory_V_AlgebraTools_heckePairIwC
import Theorems.hex_c6.hex_5d.Thm_UpperTheory_V_AlgebraTools_hkApply
import Theorems.hex_e5.hex_95.Thm_UpperTheory_V_AlgebraTools_leviMul
import Theorems.hex_29.hex_c9.Thm_UpperTheory_V_AlgebraTools_memIwC
import Theorems.hex_3a.hex_b3.Thm_UpperTheory_V_AlgebraTools_pm_apply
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


section
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
private theorem pm_diagT {k : Type} [Field k] {n : ℕ} (w : Equiv.Perm (Fin n)) (t : Fin n → kˣ) :
    diagT k (Fin n) t * pm k n w = pm k n w * diagT k (Fin n) (fun a => t (w a)) := by
  apply Units.ext
  ext a b
  have h : ∀ s : Fin n → kˣ, (diagT k (Fin n) s : Matrix (Fin n) (Fin n) k) = diagonal (fun a => (s a : k)) :=
    fun _ => val_diagT ..
  rw [Units.val_mul, Units.val_mul, h, h, diagonal_mul, mul_diagonal, pm_apply]
  split_ifs with hab
  · rw [hab, mul_comm]
  · simp
private theorem dom_fund {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {n : ℕ} {x : kˣ} (hx : IsUnif x) (m : ℕ) : Dom (fun a : Fin n => x ^ fund n m a) := by
  obtain ⟨p, -, hp⟩ := hx
  have h1 : valuation k (x : k) ≤ 1 := by rw [← hp]; exact p.2
  intro a b hab
  have : (a : ℕ) ≤ b := hab
  simp only [fund]
  split_ifs with ha hb hb
  · exact le_rfl
  · simpa using h1
  · omega
  · exact le_rfl
end

set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SmGL GlobalTheory.SplitWeil UpperTheory.V.Hi UpperTheory.V.AlgebraTools
namespace UpperTheory.V.AlgebraTools
theorem _root_.solution :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n : ℕ) (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (ρ : Representation A (GL (Fin n) k) M) (x : kˣ), IsUnif x → ∀ (i j : Fin n), (j : ℕ) = i + 1 → (∀ t : Fin n → kˣ, Dom t → valuation k (t i : k) = valuation k (t j : k) → Commute (hk ρ (iwC k n ⊤) (pm k n (Equiv.swap i j))) (hk ρ (iwC k n ⊤) (diagT k (Fin n) t))) ∧ ∃ y : Module.End A (fixd ρ (iwC k n ⊤)), hk ρ (iwC k n ⊤) (pw x (fund n j)) = hk ρ (iwC k n ⊤) (pm k n (Equiv.swap i j)) * y ∧ y * y = hk ρ (iwC k n ⊤) (pw x (fund n i)) * hk ρ (iwC k n ⊤) (pw x (fund n ((j : ℕ) + 1))) := by
  intro k _ _ _ _ n A M _ _ _ ρ x hx i j hij
  obtain ⟨F, -, hs, hd, hy⟩ := factBlock k n ⊤ i j hij
  obtain ⟨hyP, hyN⟩ := hy x hx
  have hH := (heckePairIwC k n ⊤).1
  have hss : pm k n (Equiv.swap i j) * pm k n (Equiv.swap i j) = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  refine ⟨fun t ht hv => ?_, hk ρ (iwC k n ⊤) (pm k n (Equiv.swap i j) * pw x (fund n j)), ?_, ?_⟩
  · obtain ⟨hP, hN⟩ := hd t ht
    have h1 := (leviMul A _ M ρ _ F _ _ hH hs hP (Or.inr (hN hv))).2
    have h2 := (leviMul A _ M ρ _ F _ _ hH hP hs (Or.inl (hN hv))).2
    unfold Commute SemiconjBy
    rw [h1, h2, pm_diagT]
    have hmem : diagT k (Fin n) (fun a => (t a)⁻¹ * t (Equiv.swap i j a)) ∈ iwC k n ⊤ := by
      refine Subgroup.mem_sup_right ⟨_, fun a _ => ?_, rfl⟩
      refine ((memIwC k n ⊤).2.2.2 _).2 ?_
      have hne : valuation k (t a : k) ≠ 0 := by simp
      have : valuation k (t (Equiv.swap i j a) : k) = valuation k (t a : k) := by
        rw [Equiv.swap_apply_def]
        split_ifs with ha hb
        · rw [ha, hv]
        · rw [hb, hv]
        · rfl
      simp [this, hne]
    have h3 := (hkApply A _ M ρ (iwC k n ⊤) (iwC k n ⊤) _
      (hH (pm k n (Equiv.swap i j) * diagT k (Fin n) t))).2.2 1 (one_mem _) _ hmem
    unfold hk
    rw [← h3, one_mul, mul_assoc, ← map_mul]
    congr 3
    funext a
    simp
  · rw [(leviMul A _ M ρ _ F _ _ hH hs hyP (Or.inr hyN)).2, ← mul_assoc, hss, one_mul]
  · rw [(leviMul A _ M ρ _ F _ _ hH hyP hyP (Or.inr hyN)).2]
    unfold pw
    rw [(domMul k n ⊤ A M ρ).1 _ _ (dom_fund hx _) (dom_fund hx _), mul_assoc, ← mul_assoc (diagT k (Fin n) _),
      pm_diagT, mul_assoc, ← mul_assoc, hss, one_mul, ← map_mul]
    congr 2
    funext a
    simp only [Pi.mul_apply, ← _root_.zpow_add]
    congr 1
    simp only [fund, Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> omega
end UpperTheory.V.AlgebraTools
