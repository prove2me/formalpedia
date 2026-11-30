-- Prove2me | solution 1 for GlobalTheory.HostZeroFree.real_zero_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:28.475339+00:00
-- url     : https://prove2.me/submissions/78b4da0b-818d-45a6-862c-91d638f8d15f

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow
import Theorems.hex_28.hex_79.Thm_GlobalTheory_HostZeroFree_even_quadratic_two_pow
import Theorems.hex_e1.hex_b8.Thm_GlobalTheory_HostZeroFree_chi0_inv
import Theorems.hex_41.hex_02.Thm_GlobalTheory_HostZeroFree_coprime_four_mul_two_pow
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_ba.Thm_GlobalTheory_QuadPrim_changeLevel_nat
import Theorems.hex_b8.hex_f9.Thm_GlobalTheory_QuadPrim_eq_of_eqOn_coprime
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_QuadPrim_isPrimQuad_chi8
import Theorems.hex_ff.hex_5f.Thm_GlobalTheory_RealZeros_no_real_zero
import Theorems.hex_9c.hex_29.Thm_GlobalTheory_kronSym_neg_eq_jacobiSym_and_two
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
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostZeroFree
namespace GlobalTheory.HostZeroFree
theorem _root_.solution {x eps : ℝ} {e q d N : ℕ} [NeZero N] (hq : q ≠ 0) (hd : d ≠ 0)
    (hbox : Boxq x eps q d) {χ : DirichletCharacter ℂ N} (h : GlobalTheoryTheory.IsCharE (2 ^ e) q d χ)
    (hN : N ∣ 4 * 2 ^ e * q * d) (h2 : χ ^ 2 = 1) (h1 : χ ≠ 1) {ρ : ℂ} (h0 : 0 < ρ.re)
    (him : ρ.im = 0) (hz : DirichletCharacter.LFunction χ ρ = 0) : ρ.re ≤ 1 - 1 / 400 := by
  obtain ⟨hp, i, ξ, hξ, hv⟩ := h
  obtain ⟨-, hK2⟩ := GlobalTheory.kronSym_neg_eq_jacobiSym_and_two
  have hM : 4 * 2 ^ e * q * d ≠ 0 := by positivity
  have hM8 : 8 * q * d ≠ 0 := by positivity
  have : NeZero (4 * 2 ^ e * q * d) := ⟨hM⟩
  have d3 : 4 * 2 ^ e ∣ 4 * 2 ^ e * q * d := (dvd_mul_right _ _).mul_right _
  have hξ2 : ξ ^ 2 = 1 := by
    apply DirichletCharacter.changeLevel_injective d3
    rw [map_one, map_pow]
    apply MulChar.ext
    intro u
    have hu := ZMod.val_coe_unit_coprime u
    rw [MulChar.one_apply u.isUnit, MulChar.pow_apply' _ (by norm_num),
      ← ZMod.natCast_zmod_val (u : ZMod (4 * 2 ^ e * q * d)), QuadPrim.changeLevel_nat _ _ hu]
    set a := (u : ZMod (4 * 2 ^ e * q * d)).val
    have e1 : χ (a : ZMod N) ^ 2 = 1 := by
      rw [← MulChar.pow_apply' _ (by norm_num), h2,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hu.coprime_dvd_right hN))]
    rw [hv a hu] at e1
    have hne : GlobalTheoryTheory.chi0 q d i a ≠ 0 := by
      intro h0; rw [h0] at e1; simp at e1
    have e2 : GlobalTheoryTheory.chi0 q d i a * GlobalTheoryTheory.chi0 q d i a = 1 := by
      nth_rewrite 1 [← chi0_inv]
      exact inv_mul_cancel₀ hne
    linear_combination e1 - ξ (a : ZMod (4 * 2 ^ e)) ^ 2 * e2
  have good : ∀ (Q : ℝ) (f : ℕ → ℂ), GoodAllFor Q f (8 * q * d) →
      (∀ a : ℕ, a.Coprime (8 * q * d) → χ (a : ZMod N) = f a) → ρ.re ≤ 1 - 1 / 400 := by
    intro Q f hg hf
    obtain ⟨-, -, hQ, hnz⟩ := hg N χ ⟨hp, hf⟩
    by_contra hlt
    refine hnz ρ (not_le.mp hlt) ?_ hz
    rw [him, abs_zero]
    exact (Nat.cast_nonneg N).trans hQ
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbox
  rcases even_quadratic_two_pow e ξ hξ hξ2 with hx | hx
  · have hv' : ∀ a : ℕ, a.Coprime (8 * q * d) → χ (a : ZMod N) = GlobalTheoryTheory.chi0 q d i a := by
      intro a ha
      obtain ⟨ho, hc⟩ := coprime_four_mul_two_pow (e := e) ha
      rw [hv a hc, hx a ho, mul_one]
    fin_cases i
    · exfalso
      apply h1
      obtain ⟨hN1, -⟩ := QuadPrim.eq_of_eqOn_coprime hM8 χ (1 : DirichletCharacter ℂ 1) hp
        DirichletCharacter.isPrimitive_one_level_one (fun a ha => by
          rw [hv' a ha, MulChar.one_apply (isUnit_of_subsingleton _)]; rfl)
      rw [DirichletCharacter.eq_one_iff_conductor_eq_one]
      exact (hp : χ.conductor = N).trans hN1
    · exact good _ _ b3 hv'
    · exact good _ _ b1 hv'
    · exact good _ _ b5 hv'
  · have hv' : ∀ a : ℕ, a.Coprime (8 * q * d) →
        χ (a : ZMod N) = GlobalTheoryTheory.chi8 a * GlobalTheoryTheory.chi0 q d i a := by
      intro a ha
      obtain ⟨ho, hc⟩ := coprime_four_mul_two_pow (e := e) ha
      rw [hv a hc, hx a ho, mul_comm, GlobalTheoryTheory.chi8, GlobalTheoryTheory.kron, hK2 a ho]
    fin_cases i
    · exfalso
      obtain ⟨⟨ψ, hψ, hψv⟩, -⟩ := QuadPrim.isPrimQuad_chi8
      obtain ⟨hN8, hval⟩ := QuadPrim.eq_of_eqOn_coprime hM8 χ ψ hp hψ (fun a ha => by
          obtain ⟨ho, -⟩ := coprime_four_mul_two_pow (e := e) ha
          rw [hv' a ha, hψv, GlobalTheoryTheory.chi8, GlobalTheoryTheory.kron, hK2 a ho]
          simp [GlobalTheoryTheory.chi0])
      subst hN8
      refine GlobalTheory.RealZeros.no_real_zero.2 χ (fun a => ?_) ρ.re h0 ?_
      · rw [← ZMod.natCast_zmod_val a, hval, hψv]
      · have : (ρ.re : ℂ) = ρ := Complex.ext (by simp) (by simp [him])
        rw [this]; exact hz
    · exact good _ _ b4 hv'
    · exact good _ _ b2 hv'
    · exact good _ _ b6 (fun a ha => by rw [hv' a ha, mul_assoc]; rfl)
end GlobalTheory.HostZeroFree
