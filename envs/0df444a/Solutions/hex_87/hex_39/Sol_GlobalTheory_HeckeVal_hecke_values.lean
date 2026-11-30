-- Prove2me | solution 1 for GlobalTheory.HeckeVal.hecke_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:00:51.280806+00:00
-- url     : https://prove2.me/submissions/734c69c7-bdc1-4609-be53-47466ad08be1

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Theorems.hex_f8.hex_34.Thm_GlobalTheory_HeckeVal_exists_pow_eq_mul
import Theorems.hex_22.hex_fe.Thm_GlobalTheory_HeckeVal_exists_coprime_denom
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_HeckeVal_root_value
import Theorems.hex_ab.hex_b7.Thm_GlobalTheory_HeckeVal_norm_le_one_of_denom
import Theorems.hex_84.hex_4f.Thm_GlobalTheory_HeckeVal_inc_mem_iff
import Theorems.hex_3a.hex_fc.Thm_GlobalTheory_HeckeVal_exists_denom
import Theorems.hex_9c.hex_5c.Thm_GlobalTheory_HeckeVal_exists_approx
import Theorems.hex_ab.hex_fc.Thm_GlobalTheory_HeckeVal_finite_order
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
namespace GlobalTheory.HeckeVal
theorem _root_.solution : ∀ (D : D7) (N : ℕ) (χ : HeckeU D N) (x : (AE D)ˣ), Mod1All ((χ.f x : ℂˣ) : ℂ) ∧ (IntU D x → ∃ m : ℕ, 0 < m ∧ χ.f x ^ m = 1) ∧ ∀ (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]), (∃ y : (AE D)ˣ, IntU D y ∧ ZeroAt D p (((x * y : (AE D)ˣ) : AE D) - 1)) → ‖lamC lam ((χ.f x : ℂˣ) : ℂ)‖ = 1 := by
  intro D N χ x
  have : IsCMField D.host.E := D.host.isCMField_hostE
  obtain ⟨h, b, u, hh, hu, hu', e⟩ := exists_pow_eq_mul (inc D) (OhE D)
    (fun e he => (inc_mem_iff D e).2 he) (exists_denom D) (exists_approx D) x
  obtain ⟨k, hk, hk1⟩ := finite_order χ u ⟨hu, hu'⟩
  have e1 : χ.f x ^ (h * k) = χ.f (Units.map (inc D).toMonoidHom (b ^ k)) := by
    rw [pow_mul, ← map_pow, e, map_mul, mul_pow, hk1, mul_one, map_pow, map_pow]
  have e2 := χ.aut (b ^ k)
  rw [← e1, Units.val_pow_eq_pow_val] at e2
  obtain ⟨hz, H⟩ := root_value (embT D) χ.n (b ^ k) _ (h * k) (Nat.mul_pos hh hk) e2
  refine ⟨⟨hz, fun σ => H ℂ σ fun τ => ?_⟩, finite_order χ x, ?_⟩
  · have := IsCMField.complexEmbedding_complexConj D.host.E (σ.comp τ) (b ^ k : D.host.Eˣ)
    simp only [RingHom.comp_apply] at this
    rw [this, Complex.norm_conj]
  · rintro p hp lam ⟨y, hy, hxy⟩
    obtain ⟨⟨M, hM, hMw⟩, ⟨M', hM', hMw'⟩⟩ :=
      exists_coprime_denom (OhE D) p hp.out (exists_denom D) (x * y) hxy
    have hB : Units.map (inc D).toMonoidHom b = (x * y) ^ h * (y⁻¹ ^ h * u⁻¹) := by
      rw [eq_mul_inv_of_mul_eq e.symm, mul_pow, mul_assoc, ← mul_assoc (y ^ h), ← mul_pow,
        mul_inv_cancel, one_pow, one_mul]
    have hB' : Units.map (inc D).toMonoidHom b⁻¹ = (x * y)⁻¹ ^ h * (y ^ h * u) := by
      rw [map_inv, hB, mul_inv, mul_inv, inv_inv, ← inv_pow, ← inv_pow, inv_inv]
    have i1 : IsIntegral ℤ (((M ^ h : ℕ) : D.host.E) * b) := by
      rw [← inc_mem_iff, map_mul, map_natCast]
      have : inc D b = ((Units.map (inc D).toMonoidHom b : (AE D)ˣ) : AE D) := rfl
      rw [this, hB, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Nat.cast_pow, ← mul_assoc, ← mul_pow]
      exact mul_mem (pow_mem hMw _) (mul_mem (pow_mem hy.2 _) hu')
    have i2 : IsIntegral ℤ (((M' ^ h : ℕ) : D.host.E) * (b⁻¹ : D.host.Eˣ)) := by
      rw [← inc_mem_iff, map_mul, map_natCast]
      have : inc D (b⁻¹ : D.host.Eˣ) =
        ((Units.map (inc D).toMonoidHom b⁻¹ : (AE D)ˣ) : AE D) := rfl
      rw [this, hB', Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, Nat.cast_pow, ← mul_assoc, ← mul_pow]
      exact mul_mem (pow_mem hMw' _) (mul_mem (pow_mem hy.1 _) hu)
    have key : ∀ ψ : D.host.E →+* ℂ_[p], ‖ψ (b ^ k : D.host.Eˣ)‖ = 1 := fun ψ => by
      have j1 := norm_le_one_of_denom ψ (hM.pow_left h) i1
      have j2 := norm_le_one_of_denom ψ (hM'.pow_left h) i2
      rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at j2
      have h0 : 0 < ‖ψ b‖ := norm_pos_iff.2 ((map_ne_zero _).2 b.ne_zero)
      have : ‖ψ b‖ = 1 := le_antisymm j1 ((inv_le_one₀ h0).1 j2)
      rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, this, one_pow]
    rw [lamC, dif_pos hz]
    refine H _ lam fun τ => ?_
    exact (key (lam.comp τ)).trans
      (key ((lam.comp τ).comp (IsCMField.complexConj D.host.E : D.host.E →+* D.host.E))).symm
end GlobalTheory.HeckeVal
