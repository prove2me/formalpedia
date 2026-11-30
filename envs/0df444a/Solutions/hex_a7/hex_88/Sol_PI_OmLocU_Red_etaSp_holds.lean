-- Prove2me | solution 1 for PI.OmLocU.Red.etaSp_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:32:10.371485+00:00
-- url     : https://prove2.me/submissions/a052b60f-86eb-45ce-b24e-9b792327e177

import Mathlib
import Definitions.hex_6a.hex_f0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_ResAlgOfEtaSp
import Definitions.hex_66.hex_c2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GenOfTwo
import Definitions.hex_f0.hex_31.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_EtaSpHolds
import Theorems.hex_a1.hex_6f.Thm_PI_OmLocU_Red_two_primes
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d4.hex_b0.Thm_MassDataIdxEmb_emb_of_two
import Theorems.hex_3a.hex_5d.Thm_P2M_PI_OmLocU_Red_inclR_alg__88c986b3a87a
import Theorems.hex_3b.hex_0b.Thm_P2M_PI_OmLocU_Red_sc_eq__56fb49253d7f
import Theorems.hex_99.hex_06.Thm_PI_OmLocU_Red_fix_range
import Theorems.hex_b8.hex_60.Thm_PI_OmLocU_Red_qProd_holds
import Theorems.hex_20.hex_fb.Thm_PI_OmLocU_Red_sig_sig
import Theorems.hex_c1.hex_49.Thm_PI_OmLocU_Red_theta_exists
import Theorems.hex_2c.hex_11.Thm_PI_OmLocU_Red_theta_indep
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
noncomputable section
open PI PI.OmLocU PI.OmLocU.Red
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain Formalism.UG
open PI.VolStabSW PI.OmLocU
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (ψ : AddChar (AF F) ℂ)
  (v : HeightOneSpectrum (𝓞 F))
namespace PI.OmLocU.Red
theorem _root_.solution : EtaSp σ J ψ v := by
  intro hstd hun hp
  have hcm := hstd.1
  obtain ⟨e, -⟩ := qProd_holds σ J ψ v hstd hun hp
  obtain ⟨Q, Q', hQ, hQ', hne, hl, hl'⟩ := two_primes v e
  obtain ⟨φ⟩ := MassDataIdxEmb.emb_of_two hcm.2.2.1 v Q Q' hne
  obtain ⟨θ, h3, -⟩ := theta_exists (σ := σ) (v := v) hcm
  have hind := theta_indep (σ := σ) (v := v) hcm θ h3
  set A := algebraMap (Fv F v) (Fv F v ⊗[F] E) with hA
  set T := inclR (F := F) (Fv F v) (θ : E) with hT
  have hind' : ∀ a0 a1 : Fv F v, A a0 + A a1 * T = 0 → a1 = 0 := fun a0 a1 h =>
    (hind a0 a1 (by rw [sc_eq', sc_eq']; exact h)).2
  have hnotF : ∀ c : F, algebraMap F E c ≠ (θ : E) := by
    intro c hc
    have h0 := hind' (-(algebraMap F (Fv F v) c)) 1 (by
      rw [map_neg, map_one, one_mul, hT, ← hc, inclR_alg', sc_eq', neg_add_cancel])
    exact one_ne_zero h0
  obtain ⟨t, ht⟩ := fix_range σ hcm (y := (θ : E) + σ θ) (by rw [map_add, sig_sig σ hcm, add_comm])
  obtain ⟨m, hm⟩ := fix_range σ hcm (y := (θ : E) * σ θ) (by rw [map_mul, sig_sig σ hcm, mul_comm])
  set r := φ (θ : E) with hr
  set r' := φ (σ (θ : E)) with hr'
  have hsum : A r + A r' = inclR (F := F) (Fv F v) ((θ : E) + σ θ) := by
    rw [← ht, inclR_alg', sc_eq', ← φ.commutes t, ht, map_add, map_add]
  have hprod : A r * A r' = inclR (F := F) (Fv F v) ((θ : E) * σ θ) := by
    rw [← hm, inclR_alg', sc_eq', ← φ.commutes m, hm, map_mul, map_mul]
  have hkey : (T - A r) * (T - A r') = 0 := by
    calc (T - A r) * (T - A r') = T * T - (A r + A r') * T + A r * A r' := by ring
      _ = inclR (F := F) (Fv F v) ((θ : E) * θ - ((θ : E) + σ θ) * θ + θ * σ θ) := by
          rw [hsum, hprod, hT]
          simp only [map_add, map_sub, map_mul]
      _ = 0 := by rw [show (θ : E) * θ - ((θ : E) + σ θ) * θ + θ * σ θ = 0 by ring, map_zero]
  set d := r - r' with hd
  have hd0 : d ≠ 0 := by
    intro h
    have h' : (θ : E) = σ θ := RingHom.injective φ.toRingHom (sub_eq_zero.1 h)
    obtain ⟨c, hc⟩ := fix_range σ hcm (y := (θ : E)) h'.symm
    exact hnotF c hc
  have hsq : (T - A r') * (T - A r') = A d * (T - A r') := by
    have h1 : (T - A r') * (T - A r') = (T - A r) * (T - A r') + (A r - A r') * (T - A r') := by ring
    rw [h1, hkey, zero_add, ← map_sub]
  have hinv : A d⁻¹ * A d = 1 := by rw [← map_mul, inv_mul_cancel₀ hd0, map_one]
  have hdi : d⁻¹ ≠ 0 := inv_ne_zero hd0
  refine ⟨A d⁻¹ * (T - A r'), ?_, ?_, ?_⟩
  · calc A d⁻¹ * (T - A r') * (A d⁻¹ * (T - A r')) = A d⁻¹ * A d⁻¹ * ((T - A r') * (T - A r')) := by ring
      _ = A d⁻¹ * (T - A r') * (A d⁻¹ * A d) := by rw [hsq]; ring
      _ = A d⁻¹ * (T - A r') := by rw [hinv, mul_one]
  · intro h
    exact hdi (hind' (-(d⁻¹ * r')) d⁻¹ (by rw [map_neg, map_mul]; linear_combination h))
  · intro h
    exact hdi (hind' (-(d⁻¹ * r') - 1) d⁻¹ (by rw [map_sub, map_neg, map_mul, map_one]; linear_combination h))
end PI.OmLocU.Red
