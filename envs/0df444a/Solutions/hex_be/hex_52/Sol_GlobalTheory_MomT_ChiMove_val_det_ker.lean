-- Prove2me | solution 1 for GlobalTheory.MomT.ChiMove.val_det_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:58:40.26549+00:00
-- url     : https://prove2.me/submissions/930c0ab6-7b28-4403-9eb4-2fad15aebb90

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
import Theorems.hex_65.hex_9b.Thm_GlobalTheory_MomT_ChiMove_functional_frame
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_84.hex_dc.Thm_GlobalTheory_CharValCompare_dt_eq
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_CharValCompare_dt_ne
import Theorems.hex_3c.hex_da.Thm_GlobalTheory_CharValCompare_intAt_iff
import Theorems.hex_77.hex_d2.Thm_GlobalTheory_CharValCompare_val_det_eq_one
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_24.hex_23.Thm_GlobalTheory_CharVal_intAt_iff
import Theorems.hex_18.hex_0d.Thm_GlobalTheory_RelDetIdeal_val_pos
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans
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
attribute [local simp] Formalism.L2.Host.algC_coe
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ChiMove
open GlobalTheory.CharValCompare GlobalTheory.RelDetIdeal GlobalTheory.IdealTransport
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
namespace GlobalTheory.MomT.ChiMove
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {N N'' : Submodule (𝓞 E) (Sp E n)} {f f'' : Sp E n ≃ₗ[E] Sp E n}
    (hf : IsFr P N f) (hf'' : IsFr P N'' f'') (φ : Sp E n → 𝓞 E ⧸ P.asIdeal)
    (hadd : ∀ x ∈ localization₂ P.asIdeal N, ∀ y ∈ localization₂ P.asIdeal N, φ (x + y) = φ x + φ y)
    (hsm : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.asIdeal N, φ (a • x) = Ideal.Quotient.mk P.asIdeal a * φ x)
    (hne : ∃ x ∈ N, φ x ≠ 0) (hker : ∀ y, y ∈ localization₂ P.asIdeal N'' ↔ y ∈ localization₂ P.asIdeal N ∧ φ y = 0) :
    P.valuation E (dt f'' / dt f) = WithZero.exp (-1 : ℤ) := by
  classical
  obtain ⟨c, hc⟩ := functional_frame hf φ hadd hsm
  have hstd : ∀ z : Sp E n, z ∈ stdAt E n P ↔ ∀ i, P.valuation E (z i) ≤ 1 := fun z => by
    rw [stdAt, mem_localization_standardLattice]
    simp only [intAt_iff]
  obtain ⟨j, hj⟩ : ∃ j, c j ∉ P.asIdeal := by
    by_contra H
    push Not at H
    obtain ⟨x, hx, hx0⟩ := hne
    obtain ⟨z, rfl⟩ := f.surjective x
    have hz := (hf z).1 (le_locP P _ hx)
    refine hx0 ((hc z hz).2 (Valuation.map_sum_le _ fun i _ => ?_))
    rw [map_mul, HeightOneSpectrum.valuation_of_algebraMap]
    have := (P.intValuation_le_pow_iff_mem (c i) 1).2 (by simpa using H i)
    exact (mul_le_of_le_one_right' ((hstd z).1 hz i)).trans (by simpa using this)
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer E
  have hπ0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  let M : Matrix (Fin n) (Fin n) E := (1 : Matrix (Fin n) (Fin n) E).updateRow j fun i => algebraMap (𝓞 E) E (c i) / π
  have hM : M.det = algebraMap (𝓞 E) E (c j) / π := by
    have := Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) E) j fun i => algebraMap (𝓞 E) E (c i) / π
    rw [Matrix.det_one, smul_eq_mul, mul_one] at this
    rw [← this]
    refine congrArg (fun v => Matrix.det (Matrix.updateRow 1 j v)) (funext fun k => ?_)
    simp [Finset.sum_apply, Matrix.one_apply]
  have hMj : ∀ z, M.mulVec z j = (∑ i, algebraMap (𝓞 E) E (c i) * z i) / π := fun z => by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.updateRow_self, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hMi : ∀ z i, i ≠ j → M.mulVec z i = z i := fun z i hi => by
    simp [M, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi, Matrix.one_apply]
  have hle : ∀ a : E, P.valuation E (a / π) ≤ 1 ↔ P.valuation E a ≤ WithZero.exp (-1 : ℤ) := fun a => by
    rw [map_div₀, div_le_one₀ (val_pos hπ0), hπ]
  have key : ∀ z, M.mulVec z ∈ stdAt E n P ↔ f z ∈ localization₂ P.asIdeal N'' := by
    intro z
    rw [hker, hf]
    constructor
    · intro h
      rw [hstd] at h
      have h1 := h j
      rw [hMj, hle] at h1
      have hz : z ∈ stdAt E n P := by
        rw [hstd]
        intro i
        by_cases hi : i = j
        · subst hi
          have h2 : algebraMap (𝓞 E) E (c i) * z i =
              ∑ k, algebraMap (𝓞 E) E (c k) * z k - ∑ k ∈ Finset.univ.erase i, algebraMap (𝓞 E) E (c k) * z k := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
          have h3 : P.valuation E (algebraMap (𝓞 E) E (c i) * z i) ≤ 1 := by
            rw [h2]
            refine Valuation.map_sub_le _ (h1.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega))
              (Valuation.map_sum_le _ fun k hk => ?_)
            rw [map_mul]
            exact mul_le_one' (P.valuation_le_one _) (hMi z k (Finset.ne_of_mem_erase hk) ▸ h k)
          rwa [map_mul, val_of_notMem hj, one_mul] at h3
        · exact hMi z i hi ▸ h i
      exact ⟨hz, (hc z hz).2 h1⟩
    · rintro ⟨hz, h0⟩
      rw [hstd]
      intro i
      by_cases hi : i = j
      · rw [hi, hMj, hle]
        exact (hc z hz).1 h0
      · rw [hMi z i hi]
        exact (hstd z).1 hz i
  have hd : LinearMap.det (Matrix.toLin' M ∘ₗ (f.symm : Sp E n →ₗ[E] Sp E n) ∘ₗ (f'' : Sp E n →ₗ[E] Sp E n)) =
      algebraMap (𝓞 E) E (c j) / π * (dt f'' / dt f) := by
    have h3 := LinearEquiv.det_mul_det_symm f
    have h4 := dt_ne f
    rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_toLin', hM, ← dt_eq f'']
    rw [← dt_eq f] at h3
    congr 1
    rw [eq_div_iff h4]
    linear_combination dt f'' * h3
  have hv := val_of_notMem (E := E) hj
  have h0 : LinearMap.det (Matrix.toLin' M ∘ₗ (f.symm : Sp E n →ₗ[E] Sp E n) ∘ₗ (f'' : Sp E n →ₗ[E] Sp E n)) ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (div_ne_zero ?_ hπ0) (div_ne_zero (dt_ne _) (dt_ne _))
    intro h
    simp [h] at hv
  have h1 : P.valuation E (algebraMap (𝓞 E) E (c j) / π * (dt f'' / dt f)) = 1 := by
    rw [← hd]
    exact val_det_eq_one (P := P) (LinearMap.equivOfDetNeZero _ h0) fun x => by
      rw [← hf'' x]
      have := key (f.symm (f'' x))
      rw [LinearEquiv.apply_symm_apply] at this
      exact this
  rw [map_mul, map_div₀ _ _ π, hv, hπ, one_div, inv_mul_eq_one₀ WithZero.exp_ne_zero] at h1
  exact h1.symm
end GlobalTheory.MomT.ChiMove
