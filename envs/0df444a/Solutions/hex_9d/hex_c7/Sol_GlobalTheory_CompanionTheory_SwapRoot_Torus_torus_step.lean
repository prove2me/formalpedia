-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SwapRoot.Torus.torus_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:12:33.59373+00:00
-- url     : https://prove2.me/submissions/4702ff7b-cf05-464d-b986-6c129c57f239

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReflectionRootDiagonalConj
import Theorems.hex_72.hex_5e.Thm_GlobalTheory_CompanionTheory_SwapRoot_Torus_diag_unitary
import Theorems.hex_14.hex_2f.Thm_GlobalTheory_CompanionTheory_SwapRoot_Torus_uR_mul_diag
import Theorems.hex_01.hex_81.Thm_GlobalTheory_CompanionTheory_SwapRoot_Torus_sR_conj_val
import Theorems.hex_a6.hex_82.Thm_GlobalTheory_CompanionTheory_SwapRoot_Torus_prod_compare
import Theorems.hex_f7.hex_31.Thm_P2M_GlobalTheory_CompanionTheory_SwapRoot_Torus_ordL_mul__c28e78a29d67
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_fd.hex_55.Thm_GlobalTheory_CompanionTheory_SwapRoot_cI_injective
import Theorems.hex_cf.hex_b1.Thm_GlobalTheory_CompanionTheory_SwapRoot_sR_mul_sR
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_CompanionTheory_SwapRoot_ordL_inv__22712c54635d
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot GlobalTheory.CompanionTheory.SwapRoot.Torus
namespace GlobalTheory.CompanionTheory.SwapRoot.Torus
theorem _root_.solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (ϖ : L) (σ : L →+* L) (q n : ℕ) (hU : IsUnramInv ϖ σ q) (a : ℕ) (h : 2 * (a + 2) ≤ n) (χ : Fin (n / 2) → ℂˣ) (i j : Fin (n / 2)), i.val = a → j.val = a + 1 → ∀ t : GU σ n, PositivityTheory.SphericalProduct.IsDiagM (t : GL (Fin n) L) →
    ∃ c : L, c ≠ 0 ∧ ∃ t' : GU σ n, IsBorelU t' ∧
      (∀ x : L, sR σ hU.1 a h * uR σ hU.1 a h x * t = t' * (sR σ hU.1 a h * uR σ hU.1 a h (c * x))) ∧
      chiDeltaU q (fun k => (χ k : ℂ)) t' * (q : ℂ) ^ (2 * ordL c) =
        chiDeltaU q (fun k => ((χ ∘ Equiv.swap i j) k : ℂ)) t := by
  intro L _ _ ϖ σ q n hU a h χ i j hi hj t hdiag
  have hσ := hU.1
  set d : Fin n → L := fun k => ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) k k with hddef
  have ht : ((t : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) = Matrix.diagonal d := by
    ext b e
    by_cases hbe : b = e
    · subst hbe; simp [hddef]
    · rw [hdiag b e hbe]; simp [hbe]
  have hd : ∀ k, d k ≠ 0 := fun k hk => by
    have := diag_unitary σ t d ht (⟨n - 1 - k.val, by omega⟩ : Fin n) k (by simp; omega)
    rw [hk, mul_zero] at this
    exact zero_ne_one this
  have hq : (q : ℂ) ≠ 0 := by
    have : 2 ≤ q := hU.2.2.2.2.2.1
    exact_mod_cast (by omega : q ≠ 0)
  have hsv := sR_conj_val σ hσ a h t d ht
  refine ⟨d (cI n a h 1) * (d (cI n a h 0))⁻¹, mul_ne_zero (hd _) (inv_ne_zero (hd _)),
    sR σ hσ a h * t * sR σ hσ a h, ?_, ?_, ?_⟩
  · intro b e hbe
    rw [hsv, Matrix.diagonal_apply_ne _ (ne_of_gt hbe)]
  · intro x
    have hs := sR_mul_sR σ hσ a h
    rw [mul_assoc (sR σ hσ a h) (uR σ hσ a h x) t, uR_mul_diag σ hσ a h t d ht hd x,
      mul_assoc (sR σ hσ a h * t), ← mul_assoc (sR σ hσ a h) (sR σ hσ a h), hs, one_mul, ← mul_assoc (sR σ hσ a h) t]
  · have hlt : ∀ k : Fin (n / 2), k.val < n := fun k => by have := k.2; omega
    set o : Fin (n / 2) → ℤ := fun k => ordL (d ⟨k.val, hlt k⟩) with hodef
    set o' : Fin (n / 2) → ℤ := fun k => ordL (dS a h d ⟨k.val, hlt k⟩) with ho'def
    have hL : chiDeltaU q (fun k => (χ k : ℂ)) (sR σ hσ a h * t * sR σ hσ a h) =
        ∏ k : Fin (n / 2), (χ k : ℂ) ^ (o' k) * (q : ℂ) ^ (-(o' k) * (((n : ℤ) - 1) - 2 * (k.val : ℤ))) := by
      unfold chiDeltaU
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [dif_pos (hlt k), hsv, Matrix.diagonal_apply_eq]
    have hR : chiDeltaU q (fun k => ((χ ∘ Equiv.swap i j) k : ℂ)) t =
        ∏ k : Fin (n / 2), (χ (Equiv.swap i j k) : ℂ) ^ (o k) * (q : ℂ) ^ (-(o k) * (((n : ℤ) - 1) - 2 * (k.val : ℤ))) := by
      unfold chiDeltaU
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [dif_pos (hlt k)]
      rfl
    have hci : (⟨i.val, hlt i⟩ : Fin n) = cI n a h 0 := Fin.ext (by simp [cI, hi])
    have hcj : (⟨j.val, hlt j⟩ : Fin n) = cI n a h 1 := Fin.ext (by simp [cI, hj])
    have n01 : cI n a h 0 ≠ cI n a h 1 := fun e => by simpa using cI_injective a h e
    have hoi : o i = ordL (d (cI n a h 0)) := by simp only [hodef, hci]
    have hoj : o j = ordL (d (cI n a h 1)) := by simp only [hodef, hcj]
    have hc : ordL (d (cI n a h 1) * (d (cI n a h 0))⁻¹) = o j - o i := by
      rw [ordL_mul' (hd _) (inv_ne_zero (hd _)), ordL_inv' (hd _), hoi, hoj]
      ring
    rw [hL, hR, hc]
    refine prod_compare χ _ hq _ i j (by omega) o o' ?_ ?_ ?_
    · simp only [ho'def, hci, hoj]
      simp [dS]
    · simp only [ho'def, hcj, hoi]
      simp [dS, n01.symm]
    · intro k hki hkj
      have hkn := k.2
      have e1 : ∀ p, (⟨k.val, hlt k⟩ : Fin n) ≠ cI n a h p := fun p e => by
        have := congrArg Fin.val e
        simp only [cI] at this
        have hp := p.2
        have hp' : p = 0 ∨ p = 1 := by omega
        rcases hp' with rfl | rfl
        · exact hki (Fin.ext (by simp at this; omega))
        · exact hkj (Fin.ext (by simp at this; omega))
      have e2 : ∀ p, (⟨k.val, hlt k⟩ : Fin n) ≠ cJ n a h p := fun p e => by
        have := congrArg Fin.val e
        simp only [cJ] at this
        have hp := p.2
        omega
      simp only [ho'def, hodef]
      simp [dS, e1, e2]
end GlobalTheory.CompanionTheory.SwapRoot.Torus
