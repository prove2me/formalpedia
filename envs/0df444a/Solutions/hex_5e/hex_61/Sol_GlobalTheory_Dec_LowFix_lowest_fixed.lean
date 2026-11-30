-- Prove2me | solution 1 for GlobalTheory.Dec.LowFix.lowest_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:40.162219+00:00
-- url     : https://prove2.me/submissions/332a36c9-244f-42b9-9f40-8f54d4d5ced3

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestWeightVectorFixedByLowerUnitriangular
import Theorems.hex_d1.hex_0c.Thm_GlobalTheory_Dec_LowFix_exists_deriv
import Theorems.hex_06.hex_0a.Thm_GlobalTheory_Dec_LowFix_one_add_det
import Theorems.hex_7c.hex_df.Thm_GlobalTheory_Dec_LowFix_one_add_mem
import Theorems.hex_19.hex_48.Thm_GlobalTheory_Dec_LowFix_not_cdom
import Theorems.hex_96.hex_f3.Thm_GlobalTheory_Dec_LowFix_wt_single
import Theorems.hex_a8.hex_d8.Thm_GlobalTheory_Dec_LowFix_deriv_nil
import Theorems.hex_7d.hex_19.Thm_GlobalTheory_Dec_LowFix_nil_inv_mul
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
open Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.LowFix
variable {n : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
namespace GlobalTheory.Dec.LowFix
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (abelian₂ : Fin n → ℝ) (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] (τ : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)) (w : W), Formalism.QuantumDeterminants.IsCRepOn (GlobalTheory.Dec.KC ε) τ → DifferentiableAt ℂ (fun y : Fin n → Fin n → ℂ => τ (Matrix.of y)) (fun i j => (1 : Matrix (Fin n) (Fin n) ℂ) i j) → Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) τ (-abelian₂) w → (∀ (μ : Fin n → ℝ) (v : W), v ≠ 0 → Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) τ (-μ) v → Formalism.MainNotions.S.CDom ε μ abelian₂) → ∀ y ∈ GlobalTheory.Dec.KC ε, Formalism.MainNotions.S.IsLoUni y → τ y w = w := by
  intro n ε abelian₂ W _ _ τ w hτ hdiff hw hlow y hy hyL
  obtain ⟨hτ1, hτ2⟩ := id hτ
  obtain ⟨D, hD⟩ := exists_deriv τ hdiff
  have hE : ∀ a b : Fin n, b < a → ε a = ε b → D (Matrix.single a b 1) w = 0 := by
    intro a b hab he
    by_contra hne
    exact not_cdom hab abelian₂ (hlow _ _ hne (wt_single hτ hD hw hab he))
  set N := y - 1 with hNdef
  have hyN : y = 1 + N := by rw [hNdef, add_sub_cancel]
  obtain ⟨_, hyJ⟩ := id hy
  have hNil : Nil ε N := by
    unfold Nil
    refine ⟨fun i j hij => ?_, ?_⟩
    · rcases lt_or_eq_of_le hij with h | h
      · simp [hNdef, (hyL i j).1 h, Matrix.one_apply_ne h.ne]
      · subst h
        simp [hNdef, (hyL i i).2 rfl]
    · rw [hNdef, sub_mul, mul_sub, one_mul, mul_one, hyJ]
  obtain ⟨hNil1, _⟩ := id hNil
  have hderiv : ∀ s : ℂ, HasDerivAt (fun u : ℂ => τ (1 + u • N) w) 0 s := by
    intro s
    set A := 1 + s • N with hA
    have hdet : IsUnit A.det := by
      rw [hA, one_add_det hNil1 s]
      exact isUnit_one
    set M := A⁻¹ * N with hM
    have hMN : Nil ε M := nil_inv_mul hNil s
    have hAmem : A ∈ KC ε := one_add_mem hNil s
    have hfac : ∀ u : ℂ, 1 + u • N = A * (1 + (u - s) • M) := by
      intro u
      rw [mul_add, mul_one, hM, mul_smul_comm, ← mul_assoc, Matrix.mul_nonsing_inv _ hdet, one_mul, hA,
        add_assoc, ← add_smul, add_sub_cancel]
    have hM0 : HasDerivAt (fun h : ℂ => τ (1 + h • M) w) 0 (s - s) := by
      rw [sub_self, ← deriv_nil hE hMN]
      exact hD M w
    have hsh : HasDerivAt (fun u : ℂ => u - s) 1 s := (hasDerivAt_id s).sub_const s
    have hc2 := (τ A).hasFDerivAt.comp_hasDerivAt s (HasDerivAt.scomp (h := fun u : ℂ => u - s) s hM0 hsh)
    rw [smul_zero, map_zero] at hc2
    refine hc2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)
    simp only [Function.comp_apply]
    rw [hfac u, hτ2 _ hAmem _ (one_add_mem hMN _), ContinuousLinearMap.comp_apply]
  have hconst : (fun u : ℂ => τ (1 + u • N) w) 1 = (fun u : ℂ => τ (1 + u • N) w) 0 :=
    is_const_of_deriv_eq_zero (by intro s; exact (hderiv s).differentiableAt)
      (fun s => (hderiv s).deriv) 1 0
  simp only [one_smul, zero_smul, add_zero] at hconst
  rw [hyN, hconst, hτ1, ContinuousLinearMap.one_apply]
end GlobalTheory.Dec.LowFix
