-- Prove2me | solution 1 for GlobalTheory.WeilM.SplitModel.inv_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:23:24.196074+00:00
-- url     : https://prove2.me/submissions/aa110c5d-9e46-4e33-9c57-1db4093ebc8d

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AdelicAdmissibleSmul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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



set_option autoImplicit false
noncomputable section
open Matrix
open scoped NNReal Classical
open GlobalTheory GlobalTheory.WeilM GlobalTheory.WeilM.SplitModel
variable {K : Type} [Field K]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable [Invertible (2 : K)]
variable [Fintype K]
namespace GlobalTheory.WeilM.SplitModel
theorem _root_.solution (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (l : ((Unit ⊕ Unit → K) → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ (z : Matrix Unit Unit (K × K)) φ, l ((darb (dbl (J₁ K)) herm_dbl).rho ψ (z * (diagCols Unit : Matrix (Unit ⊕ Unit) Unit (K × K))ᵀ) φ) = l φ)
    (g : GL (Unit ⊕ Unit) K) (s : K) (hg : ((g : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ fun _ => (1 : K)) = fun _ => s)
    (φ : (Unit ⊕ Unit → K) → ℂ) :
    l (fun x => φ (((g⁻¹ : GL _ K) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ x)) = l φ := by
  have rho : ∀ (a b : K) φ, (darb (dbl (J₁ K)) herm_dbl).rho ψ ((Matrix.of fun _ _ => (a, b) : Matrix Unit Unit (K × K)) * (diagCols Unit : Matrix (Unit ⊕ Unit) Unit (K × K))ᵀ) φ =
      fun x => ψ ((x (.inl ()) - x (.inr ())) * b) * φ (x + fun _ => a) := by
    intro a b φ
    funext x
    have : (darb (dbl (J₁ K)) herm_dbl).e ((Matrix.of fun _ _ => (a, b) : Matrix Unit Unit (K × K)) * (diagCols Unit : Matrix (Unit ⊕ Unit) Unit (K × K))ᵀ) =
        (fun _ => a, Sum.elim (fun _ => b) (fun _ => -b)) := by
      have hz : ((Matrix.of fun _ _ => (a, b) : Matrix Unit Unit (K × K)) * (diagCols Unit : Matrix (Unit ⊕ Unit) Unit (K × K))ᵀ) =
          Matrix.of fun _ _ => (a, b) := by
        ext i (j | j) : 2 <;> rw [Matrix.mul_apply] <;> simp [diagCols]
      rw [hz]
      ext (j | j) <;> simp [darb, dbl, J₁, mulVec, dotProduct]
    simp only [Darboux.rho, schr, this]
    congr 2
    simp [dotProduct]; ring
  set m : (Unit ⊕ Unit → K) → ℂ := fun x => l (Pi.single x 1) with hm
  have off : ∀ x, x (.inl ()) ≠ x (.inr ()) → m x = 0 := by
    intro x hx
    obtain ⟨b, hb⟩ := AddChar.ne_one_iff.mp hψ
    have h := hl (Matrix.of fun _ _ => (0, (x (.inl ()) - x (.inr ()))⁻¹ * b)) (Pi.single x 1)
    rw [rho] at h
    have e : (fun y : Unit ⊕ Unit → K => ψ ((y (.inl ()) - y (.inr ())) * ((x (.inl ()) - x (.inr ()))⁻¹ * b)) *
        (Pi.single x 1 : (Unit ⊕ Unit → K) → ℂ) (y + fun _ => 0)) = ψ b • (Pi.single x 1 : (Unit ⊕ Unit → K) → ℂ) := by
      funext y
      have : (y + fun _ => 0) = y := by ext; simp
      rw [this]
      by_cases hy : y = x
      · subst hy
        rw [mul_inv_cancel_left₀ (sub_ne_zero.mpr hx)]; simp
      · simp [hy]
    rw [e, map_smul, smul_eq_mul] at h
    have : (ψ b - 1) * m x = 0 := by rw [sub_mul, one_mul, sub_eq_zero]; exact h
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hb)
  have dia : ∀ a : K, m (fun _ => a) = m 0 := by
    intro a
    have h := hl (Matrix.of fun _ _ => (a, 0)) (Pi.single (fun _ => a) 1)
    rw [rho] at h
    rw [hm]
    simp only
    rw [← h]
    congr 1
    funext y
    by_cases hy : y = 0
    · subst hy; simp
    · have : (y + fun _ => a) ≠ fun _ => a := fun hh => hy (by simpa using hh)
      simp [hy, this]
  have cst : ∀ x : Unit ⊕ Unit → K, x (.inl ()) = x (.inr ()) → x = fun _ => x (.inl ()) := by
    intro x hx
    ext (j | j)
    · rfl
    · exact hx.symm
  have gc : ∀ a : K, (g : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ (fun _ => a) = fun _ => a * s := by
    intro a
    have : (fun _ : Unit ⊕ Unit => a) = a • fun _ => (1 : K) := by ext; simp
    rw [this, mulVec_smul, hg]; ext; simp
  have inj : ∀ x y : Unit ⊕ Unit → K, (g : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ x = (g : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ y → x = y := by
    intro x y h
    have := congrArg (fun v => ((g⁻¹ : GL _ K) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ v) h
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using this
  have hs : s ≠ 0 := by
    intro h0
    have := inj (fun _ => 1) (fun _ => 0) (by rw [gc, gc, h0]; simp)
    exact one_ne_zero (congrFun this (.inl ()))
  have mg : ∀ x, m ((g : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ x) = m x := by
    intro x
    by_cases hx : x (.inl ()) = x (.inr ())
    · rw [cst x hx, gc, dia, dia]
    · rw [off x hx]
      apply off
      intro h
      have h1 := cst _ h
      set b := ((g : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ x) (.inl ())
      have := inj x (fun _ => b / s) (by rw [h1, gc, div_mul_cancel₀ _ hs])
      exact hx (by rw [this])
  have key : l ∘ₗ LinearMap.funLeft ℂ ℂ (fun x : Unit ⊕ Unit → K => ((g⁻¹ : GL _ K) : Matrix (Unit ⊕ Unit) (Unit ⊕ Unit) K) *ᵥ x) = l := by
    refine LinearMap.pi_ext' fun x => LinearMap.ext_ring ?_
    have := mg x
    simp only [hm] at this
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    rw [← this]
    congr 1
    funext y
    simp only [LinearMap.funLeft_apply, Pi.single_apply]
    congr 1
    apply propext
    constructor
    · intro h; rw [← h, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · intro h; rw [h, mulVec_mulVec, Units.inv_mul, one_mulVec]
  exact LinearMap.congr_fun key φ
end GlobalTheory.WeilM.SplitModel
