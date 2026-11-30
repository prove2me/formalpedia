-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.finrank_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:24:07.234627+00:00
-- url     : https://prove2.me/submissions/58a92676-f8c6-4822-a2de-863f60105780

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
namespace GlobalTheory.RadicalAlg
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]
    [FiniteDimensional ℂ M]
    (σ : M →+ M) (hσ : ∀ x, σ (σ x) = x) (hc : ∀ (c : ℂ) x, σ (c • x) = star c • σ x)
    (S : Submodule ℂ M) (hS : ∀ x ∈ S, σ x ∈ S) (P : Submodule ℝ M)
    (hP : ∀ x, x ∈ P ↔ x ∈ S ∧ σ x = x) : Module.finrank ℝ P = Module.finrank ℂ S := by
  haveI : FiniteDimensional ℝ M := Module.Finite.trans ℂ M
  let m : M ≃ₗ[ℝ] M := (LinearEquiv.smulOfNeZero ℂ M Complex.I Complex.I_ne_zero).restrictScalars ℝ
  have hm : ∀ x, m x = Complex.I • x := fun x => rfl
  let P' := P.map (m : M →ₗ[ℝ] M)
  have hP' : Module.finrank ℝ P' = Module.finrank ℝ P := LinearEquiv.finrank_map_eq m P
  have hinf : P ⊓ P' = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, y, hy, rfl⟩
    have h1 := ((hP _).mp hx).2
    have h2 := ((hP _).mp hy).2
    simp only [LinearEquiv.coe_coe, hm] at h1 ⊢
    rw [hc, h2] at h1
    have h3 : (2 : ℂ) • (Complex.I • y) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      simp
    simpa using h3
  have hsup : P ⊔ P' = S.restrictScalars ℝ := by
    apply le_antisymm
    · refine sup_le (fun x hx => ((hP _).mp hx).1) ?_
      rintro x ⟨y, hy, rfl⟩
      exact S.smul_mem _ ((hP _).mp hy).1
    · intro x hx
      have hx' : x ∈ S := hx
      have e : x = (1 / 2 : ℂ) • (x + σ x) + m ((-Complex.I / 2) • (x - σ x)) := by
        rw [hm, smul_smul]
        have : Complex.I * (-Complex.I / 2) = 1 / 2 := by
          linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I
        rw [this]
        module
      rw [e]
      refine Submodule.add_mem_sup ((hP _).mpr ⟨S.smul_mem _ (S.add_mem hx' (hS _ hx')), ?_⟩)
        ⟨_, (hP _).mpr ⟨S.smul_mem _ (S.sub_mem hx' (hS _ hx')), ?_⟩, rfl⟩
      · rw [hc, map_add, hσ, add_comm]; simp
      · rw [hc, map_sub, hσ]
        have : star (-Complex.I / 2) = Complex.I / 2 := by simp
        rw [this]
        module
  have h := Submodule.finrank_sup_add_finrank_inf_eq P P'
  rw [hsup, hinf, finrank_bot, hP'] at h
  have h2 : Module.finrank ℝ (S.restrictScalars ℝ) = 2 * Module.finrank ℂ S := by
    rw [← Complex.finrank_real_complex, Module.finrank_mul_finrank]
    rfl
  omega
end GlobalTheory.RadicalAlg
