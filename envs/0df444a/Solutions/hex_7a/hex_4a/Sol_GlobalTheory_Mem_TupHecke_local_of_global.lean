-- Prove2me | solution 1 for GlobalTheory.Mem.TupHecke.local_of_global
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:11:59.949156+00:00
-- url     : https://prove2.me/submissions/9c0696c4-f257-4675-921f-32624a1ff077

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Theorems.hex_62.hex_62.Thm_GlobalTheory_Mem_TupHecke_cong_sing
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_46.Thm_GlobalTheory_AdLat_valued_natCast_le_one
import Theorems.hex_15.hex_8e.Thm_GlobalTheory_AdLat_valued_natCast_ne_zero
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_87.hex_7a.Thm_GlobalTheory_Idele_exists_exp_neg_lt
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TupHecke
variable {L : Type} [Field L] [NumberField L]
variable {G : Type} [CommGroup G]
namespace GlobalTheory.Mem.TupHecke
theorem _root_.solution {N : ℕ} (hN : 0 < N) (ψ : FI L →* G) (hψ : ∀ u, Cong N u → ψ u = 1)
    (P : HeightOneSpectrum (𝓞 L)) (h : ∀ k : Lˣ, ψ (sing P (atFin P k)) = 1) (x : (P.adicCompletion L)ˣ) :
    ψ (sing P x) = 1 := by
  have hx0 : Valued.v (x : P.adicCompletion L) ≠ 0 := by simp
  have hN0 := GlobalTheory.AdLat.valued_natCast_ne_zero P hN
  obtain ⟨n, hn⟩ := GlobalTheory.Idele.exists_exp_neg_lt (mul_ne_zero hx0 hN0)
  have hd : DenseRange (algebraMap L (P.adicCompletion L)) := HeightOneSpectrum.denseRange_algebraMap (K := L) P
  have ho : IsOpen ((fun y : P.adicCompletion L => (x : P.adicCompletion L) - y) ⁻¹'
      {z | Valued.v z ≤ WithZero.exp (-(n : ℤ))}) :=
    (GlobalTheory.Idele.isOpen_valued_le (K := L) P (-(n : ℤ))).preimage (by fun_prop)
  obtain ⟨k, hk⟩ := hd.exists_mem_open ho ⟨x, by simp⟩
  have hk1 : Valued.v ((x : P.adicCompletion L) - algebraMap L _ k) <
    Valued.v (x : P.adicCompletion L) * Valued.v (N : P.adicCompletion L) := lt_of_le_of_lt hk hn
  have hk2 : Valued.v (algebraMap L (P.adicCompletion L) k) = Valued.v (x : P.adicCompletion L) := by
    have := Valuation.map_sub_eq_of_lt_left Valued.v
      (hk1.trans_le (mul_le_of_le_one_right' (GlobalTheory.AdLat.valued_natCast_le_one P N)))
    rwa [sub_sub_cancel] at this
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hk2
    exact hx0 hk2.symm
  have e : x = atFin P (Units.mk0 k hk0) * ((atFin P (Units.mk0 k hk0))⁻¹ * x) := by simp
  have ev : ((atFin P (Units.mk0 k hk0) : (P.adicCompletion L)ˣ) : P.adicCompletion L) = algebraMap L _ k := rfl
  have hk3 : algebraMap L (P.adicCompletion L) k ≠ 0 := by simpa using hk0
  rw [e, map_mul, map_mul, h, one_mul]
  refine hψ _ (cong_sing ?_ ?_)
  · unfold IsUnitAt
    rw [Units.val_mul, Units.val_inv_eq_inv_val, ev, map_mul, map_inv₀, hk2, inv_mul_cancel₀ hx0]
  · rw [Units.val_mul, Units.val_inv_eq_inv_val, ev]
    have e2 : (algebraMap L (P.adicCompletion L) k)⁻¹ * x - 1 =
      (algebraMap L (P.adicCompletion L) k)⁻¹ * (x - algebraMap L _ k) := by field_simp
    rw [e2, map_mul, map_inv₀, hk2, inv_mul_le_iff₀ (zero_lt_iff.2 hx0)]
    exact hk1.le
end GlobalTheory.Mem.TupHecke
