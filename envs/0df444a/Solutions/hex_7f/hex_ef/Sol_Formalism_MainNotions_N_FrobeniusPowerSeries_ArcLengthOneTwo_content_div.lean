-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo.content_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:32:16.753658+00:00
-- url     : https://prove2.me/submissions/837a4af4-86c8-42ab-b36d-a9314d7bc6dc

import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_6b.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_RingDataOfCaseAOfP9
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
import Definitions.hex_e1.hex_78.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentStep
import Theorems.hex_ed.hex_f5.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthOneTwo_expand
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_df.hex_2c.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_addVal_coef
import Theorems.hex_7d.hex_8b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_coef_ne_zero
import Theorems.hex_ea.hex_75.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_l_unit_mul
import Theorems.hex_72.hex_a7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
theorem _root_.solution {l : ℕ} [hlp : Fact l.Prime] (hl : (l : O) ∈ IsLocalRing.maximalIdeal O)
    (hl0 : (l : O) ≠ 0) {P Q w ε U₀ U₁ : O⟦X⟧} (hε : IsUnit ε)
    (hP : P = C (l : O) * ε + w * Q ^ l) (hPd : IsDist P) (hPw : 1 ≤ wdeg P) (b₀ y κ : ℕ) (hy : 1 ≤ y)
    (x : O) (heq : C (l : O) ^ κ * U₀ - Q ^ b₀ * C x = P ^ y * U₁) :
    ∃ x' : O, x = (l : O) ^ (κ - deA l b₀ y) * x' := by
  classical
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [hx0, mul_zero]⟩
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨v, hv⟩ := ContPA.l_unit_mul hϖ hl0
  set E := (IsDiscreteValuationRing.addVal O (l : O)).toNat with hE
  set a := b₀ / l + 1 with ha
  set i₀ := min a (y - 1) with hi₀
  have hla : b₀ ≤ l * a := by
    have h1 := Nat.div_add_mod b₀ l
    have h2 := Nat.mod_lt b₀ hlp.out.pos
    rw [ha, mul_add, mul_one]; omega
  have hmem : C x * (w * Q ^ l) ^ a ∈ Ideal.span {P ^ y, C ϖ ^ (E * κ)} := by
    have h1 : Q ^ b₀ * C x ∈ Ideal.span {P ^ y, C ϖ ^ (E * κ)} := by
      have e : Q ^ b₀ * C x = C ((v : O) ^ κ) * C ϖ ^ (E * κ) * U₀ - P ^ y * U₁ := by
        rw [← heq, hv]; simp only [map_mul, map_pow]; ring
      rw [e]
      refine Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))) (Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_insert _ _)))
    have h2 : C x * (w * Q ^ l) ^ a = w ^ a * Q ^ (l * a - b₀) * (Q ^ b₀ * C x) := by
      have hsplit : Q ^ (l * a) = Q ^ (l * a - b₀) * Q ^ b₀ := by rw [← pow_add, Nat.sub_add_cancel hla]
      rw [mul_pow, ← pow_mul, hsplit]; ring
    rw [h2]; exact Ideal.mul_mem_left _ _ h1
  rw [expand l a hP x] at hmem
  have hu : ∀ i ∈ Finset.range (a + 1), IsUnit ((-ε) ^ (a - i)) := fun i _ => hε.neg.pow _
  have hc : ∀ i ∈ Finset.range (a + 1), x * ((a.choose i : O) * (l : O) ^ (a - i)) ≠ 0 := by
    intro i hi
    exact mul_ne_zero hx0 (ContPA.coef_ne_zero hl hl0 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
  have key := (Mprime hϖ hPd hPw (Finset.range (a + 1)) (fun i => (-ε) ^ (a - i)) hu
    (fun i => x * ((a.choose i : O) * (l : O) ^ (a - i))) hc y (E * κ)).mp hmem i₀
    (Finset.mem_range.mpr (by omega)) (by omega)
  rw [IsDiscreteValuationRing.addVal_mul, ContPA.addVal_coef hl hl0 (by omega : i₀ ≤ a)] at key
  have hde : deA l b₀ y = a - i₀ + padicValNat l (a.choose i₀) := rfl
  have hdiv : ϖ ^ (E * (κ - deA l b₀ y)) ∣ x := by
    rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_one, hde]
    generalize IsDiscreteValuationRing.addVal O x = t at key ⊢
    generalize a - i₀ + padicValNat l (a.choose i₀) = D at key ⊢
    induction t using ENat.recTopCoe with
    | top => exact le_top
    | coe m =>
      have k1 : E * κ ≤ m + E * D := by exact_mod_cast key
      have k2 : E * (κ - D) ≤ m := by
        by_cases hκ : κ ≤ D
        · rw [Nat.sub_eq_zero_of_le hκ, mul_zero]; exact Nat.zero_le _
        · have h3 : E * (κ - D) + E * D = E * κ := by rw [← mul_add, Nat.sub_add_cancel (by omega)]
          generalize E * (κ - D) = X₁ at h3 ⊢
          generalize E * D = X₂ at h3 k1
          generalize E * κ = X₃ at h3 k1
          omega
      exact_mod_cast k2
  obtain ⟨x', hx'⟩ := hdiv
  refine ⟨((v⁻¹ : Oˣ) : O) ^ (κ - deA l b₀ y) * x', ?_⟩
  have hvv : (v : O) ^ (κ - deA l b₀ y) * ((v⁻¹ : Oˣ) : O) ^ (κ - deA l b₀ y) = 1 := by
    rw [← mul_pow, Units.mul_inv, one_pow]
  rw [hx', hv]
  linear_combination (-(ϖ ^ (E * (κ - deA l b₀ y)) * x')) * hvv
end Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthOneTwo
