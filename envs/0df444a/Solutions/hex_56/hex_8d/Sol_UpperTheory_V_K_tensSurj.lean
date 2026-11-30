-- Prove2me | solution 1 for UpperTheory.V.K.tensSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:41:29.933576+00:00
-- url     : https://prove2.me/submissions/a6283090-d698-407d-acd3-f283154fce38

import Mathlib
import Definitions.hex_07.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LengthEqLengthInvariantsOfTorsionLevels
import Definitions.hex_fd.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TensSurj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CycInertial.coe_gen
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
open scoped TensorProduct
open GlobalTheory.TateLimit
private theorem UpperTheory.V.K.padic_int_eq_int_add_mul (l : ℕ) [Fact l.Prime] (a : ℤ_[l]) (N : ℕ) (hN : 0 < N) :
    ∃ (k : ℤ) (b : ℤ_[l]), a = (k : ℤ_[l]) + (N : ℤ_[l]) * b := by
  have hN0 : (N : ℤ_[l]) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 := PadicInt.unitCoeff_spec hN0
  have h2 := PadicInt.appr_spec (N : ℤ_[l]).valuation a
  rw [Ideal.mem_span_singleton] at h2
  obtain ⟨c, hc⟩ := h2
  refine ⟨(a.appr (N : ℤ_[l]).valuation : ℕ), ((PadicInt.unitCoeff hN0)⁻¹ : ℤ_[l]ˣ) * c, ?_⟩
  have h3 : (N : ℤ_[l]) * (((PadicInt.unitCoeff hN0)⁻¹ : ℤ_[l]ˣ) * c)
      = (l : ℤ_[l]) ^ (N : ℤ_[l]).valuation * c := by
    generalize PadicInt.unitCoeff hN0 = u at h1 ⊢
    generalize (l : ℤ_[l]) ^ (N : ℤ_[l]).valuation = q at h1 ⊢
    rw [h1]
    calc (u : ℤ_[l]) * q * (((u⁻¹ : ℤ_[l]ˣ) : ℤ_[l]) * c)
        = ((u : ℤ_[l]) * ((u⁻¹ : ℤ_[l]ˣ) : ℤ_[l])) * (q * c) := by ring
      _ = q * c := by rw [Units.mul_inv, one_mul]
  rw [h3, ← hc]
  push_cast
  ring
end

set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.TateLimit
namespace UpperTheory.V.K
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (T : Type) [AddCommGroup T], AddMonoid.IsTorsion T → Function.Surjective (fun t : T => ((1 : ℤ_[l]) ⊗ₜ[ℤ] t : ℤ_[l] ⊗[ℤ] T)) := by
  intro l _ T _ hT x
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨s + t, by simp [TensorProduct.tmul_add]⟩
  | tmul a t =>
    obtain ⟨N, hN, hNt⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (hT t)
    obtain ⟨k, b, rfl⟩ := UpperTheory.V.K.padic_int_eq_int_add_mul l a N hN
    refine ⟨k • t, ?_⟩
    have e1 : ((N : ℤ_[l]) * b) ⊗ₜ[ℤ] t = (0 : ℤ_[l] ⊗[ℤ] T) := by
      have : (N : ℤ_[l]) * b = (N : ℤ) • b := by simp
      rw [this, TensorProduct.smul_tmul, natCast_zsmul, hNt, TensorProduct.tmul_zero]
    have e2 : (k : ℤ_[l]) = k • (1 : ℤ_[l]) := by simp
    show (1 : ℤ_[l]) ⊗ₜ[ℤ] (k • t) = _
    rw [TensorProduct.add_tmul, e1, add_zero, e2, TensorProduct.smul_tmul]
end UpperTheory.V.K
