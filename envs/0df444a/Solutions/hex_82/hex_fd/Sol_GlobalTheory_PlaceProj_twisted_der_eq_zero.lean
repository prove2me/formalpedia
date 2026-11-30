-- Prove2me | solution 1 for GlobalTheory.PlaceProj.twisted_der_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:12:05.54905+00:00
-- url     : https://prove2.me/submissions/ccf75270-7d6a-4d3c-ad9b-6886b889e7be

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem
import Theorems.hex_b3.hex_c3.Thm_GlobalTheory_PlaceProj_mm_l_mul
import Theorems.hex_94.hex_85.Thm_GlobalTheory_PlaceProj_v_eq_zero_of_mm_sub_one
import Theorems.hex_e3.hex_ed.Thm_GlobalTheory_PlaceProj_v_eq_zero_of_mm_add_one
import Theorems.hex_fb.hex_e0.Thm_GlobalTheory_PlaceProj_ge_of_unit_mul
import Theorems.hex_14.hex_25.Thm_GlobalTheory_PlaceProj_eq_zero_of_forall_ge
import Theorems.hex_95.hex_5c.Thm_Formalism_BaseCaseIdentities_OrdGE_mono
import Theorems.hex_aa.hex_42.Thm_Formalism_BaseCaseIdentities_OrdGE_pow
import Theorems.hex_6c.hex_37.Thm_Formalism_BaseCaseIdentities_OrdGE_sub
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_dd.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_l_mul
import Theorems.hex_8d.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mono
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_65.hex_f0.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sub
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_52.hex_f3.Thm_Formalism_L2_FormalSeriesBounds_VF_ge_natCast
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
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
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.PlaceProj
theorem _root_.solution {O : Type} [CommRing O] (χ e : O →+* C) (hχ : ∀ x, V.Ge 0 (χ x))
    (he : ∀ x, V.Ge 0 (e x)) (hce : ∀ x, V.MM (χ x - e x)) (ε : O) (hε : ∃ y, ε * ε - ε = (V.l : O) * y)
    (hε1 : V.MM (e ε - 1)) (k : ℕ) (hk : k ≠ 0) (hfr : ∀ x, ∃ y, ε * (x ^ V.l ^ k - x) = (V.l : O) * y)
    (D : O →+ C) (hD : ∀ x y, D (x * y) = χ x * D y + D x * e y) (w : ℝ) (hw : ∀ x, V.Ge w (D x)) (x : O) :
    D x = 0 := by
  have hl : ∀ y, D ((V.l : O) * y) = (V.l : C) * D y := fun y => by
    rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hχ1 : V.MM (χ ε - 1) := by simpa using mm_add (hce ε) hε1
  have hpow : ∀ x (n : ℕ), ∃ S, D (x ^ (n + 1)) = S * D x ∧ V.MM (S - ((n + 1 : ℕ) : C) * e x ^ n) := by
    intro x n
    induction n with
    | zero => exact ⟨1, by simp, by simpa using mm_zero⟩
    | succ n ih =>
      obtain ⟨S, h1, h2⟩ := ih
      refine ⟨χ x * S + e x ^ (n + 1), ?_, ?_⟩
      · rw [pow_succ' x (n + 1), hD, h1, map_pow]; ring
      · have := mm_add (mm_mul (hχ x) h2) (mm_mul ((VF.ge_natCast (n + 1)).mul_int ((he x).pow n)) (hce x))
        convert this using 1; push_cast; ring
  have step : ∀ w : ℝ, (∀ x, V.Ge w (D x)) → ∀ x, V.Ge (1 + w) (D x) := by
    intro w hw x
    have h1 : V.Ge (1 + w) (D ε) := by
      obtain ⟨y, hy⟩ := hε
      have h := congrArg D hy
      rw [map_sub, hD, hl] at h
      apply ge_of_unit_mul (u := χ ε + e ε - 1)
      · apply v_eq_zero_of_mm_sub_one
        convert mm_add hχ1 hε1 using 1; ring
      · convert (hw y).l_mul using 1
        rw [← h]; ring
    obtain ⟨y, hy⟩ := hfr x
    have h := congrArg D hy
    rw [hD, hl] at h
    have h2 : V.Ge (1 + w) (D (x ^ V.l ^ k - x)) := by
      apply ge_of_unit_mul (v_eq_zero_of_mm_sub_one hχ1)
      convert ((hw y).l_mul).sub ((he (x ^ V.l ^ k - x)).mul_int h1) using 1
      rw [← h]; ring
    obtain ⟨m, hm⟩ : ∃ m, V.l ^ k = m + 1 := ⟨V.l ^ k - 1, by
      have := pow_pos V.l_prime.pos k; omega⟩
    obtain ⟨S, hS1, hS2⟩ := hpow x m
    rw [map_sub, hm, hS1] at h2
    have hS : V.MM S := by
      rw [← hm] at hS2
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      have := mm_add hS2 (mm_l_mul (((VF.ge_natCast V.l).pow k').mul_int ((he x).pow m)))
      convert this using 1; push_cast; rw [pow_succ]; ring
    apply ge_of_unit_mul (u := S - 1)
    · apply v_eq_zero_of_mm_add_one; simpa using hS
    · convert h2 using 1; ring
  have hall : ∀ n : ℕ, ∀ x, V.Ge (n + w) (D x) := by
    intro n
    induction n with
    | zero => simpa using hw
    | succ n ih => intro x; convert step _ ih x using 1; push_cast; ring
  apply eq_zero_of_forall_ge (V := V)
  intro N
  obtain ⟨n, hn⟩ := exists_nat_ge (N - w)
  exact (hall n x).mono (by linarith)
end GlobalTheory.PlaceProj
