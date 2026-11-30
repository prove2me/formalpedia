-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.CovH.exists_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T04:47:12.553747+00:00
-- url     : https://prove2.me/submissions/9115ee15-6b43-4566-bbf9-420a43510e18

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Definitions.hex_21.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualTupleIdealsCastAdd
import Definitions.hex_ce.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralUnipotentMiddleRowMemHomLattice
import Definitions.hex_db.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeInverseDifferentPowMulLattice
import Definitions.hex_4c.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeMiddleLatticeHomLatticeIdeal
import Theorems.hex_c6.hex_4d.Thm_GlobalTheory_SnMass_VolN_CovH_isLattice_lineLat
import Theorems.hex_60.hex_9c.Thm_GlobalTheory_SnMass_VolN_CovH_inv_gS
import Theorems.hex_1d.hex_a5.Thm_GlobalTheory_SnMass_VolN_CovH_detNorm_gS
import Theorems.hex_20.hex_7b.Thm_GlobalTheory_SnMass_VolN_CovH_detNorm_gC
import Theorems.hex_11.hex_29.Thm_GlobalTheory_SnMass_VolN_CovH_covAt_line
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_77.Thm_GlobalTheory_HomCovolume_HasCov_of_measurePreserving
import Theorems.hex_d9.hex_33.Thm_GlobalTheory_HomCovolume_homCovolume
import Theorems.hex_61.hex_07.Thm_GlobalTheory_HomCovolume_measurePreserving_of_ball
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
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
attribute [local simp] GlobalTheory.mem_prodLpLattice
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open scoped TensorProduct ENNReal nonZeroDivisors
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.CovH
open GlobalTheory.HomCovolume GlobalTheory.SnMass.FrameDual GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable (E : Type) [Field E] [NumberField E]
attribute [local instance] haar_two haar_three
namespace GlobalTheory.SnMass.VolN.CovH
theorem _root_.solution (hE : IsTotallyComplex E) {m : ℕ} (Λ' : Submodule (𝓞 E) (Fin m → E))
    (hΛ' : Submodule.IsLattice E Λ') (C : InfinitePlace E → Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ w, IsUnit (C w).det) {I : FractionalIdeal (𝓞 E)⁰ E} (hI : I ≠ 0) {c : ℝ} (hc : 0 < c) :
    ∃ L : Submodule ℤ (InfinitePlace E → Fin m → ℂ),
      (∀ z, z ∈ L ↔ ∃ T : Matrix (Fin 1) (Fin m) E, (∀ y ∈ Λ', (T *ᵥ y) 0 ∈ I) ∧
        ∀ w l, z w l = (c : ℂ) * (T.map w.embedding * (C w)⁻¹) 0 l) ∧
      HasCov volume L (((FractionalIdeal.absNorm I : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E *
          c ^ (2 * Fintype.card (InfinitePlace E))) ^ m *
        (Formalism.HermitianLatticesTheory.vInv E ^ (Formalism.HermitianLatticesTheory.fDeg E * m) / covAt E m (latAt E m Λ' (gC E C)))) := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  let L₃ : Submodule ℤ (InfinitePlace E → Fin 1 → Fin m → ℂ) :=
    { carrier := {z | ∃ T : Matrix (Fin 1) (Fin m) E, (∀ y ∈ Λ', T *ᵥ y ∈ lineLat E I) ∧
        ∀ w, Matrix.of (z w) = (Matrix.of (gS E c w))⁻¹ * T.map w.embedding * Matrix.of (gC E C w)}
      add_mem' := by
        rintro a b ⟨T, hT, h⟩ ⟨T', hT', h'⟩
        refine ⟨T + T', fun y hy => ?_, fun w => ?_⟩
        · rw [Matrix.add_mulVec]
          exact Submodule.add_mem _ (hT y hy) (hT' y hy)
        · have e : (T + T').map w.embedding = T.map w.embedding + T'.map w.embedding := by
            ext i j; simp
          rw [e, Matrix.mul_add, Matrix.add_mul, ← h, ← h']
          rfl
      zero_mem' := ⟨0, fun y _ => by simp [Submodule.zero_mem], fun w => by
        have e : (0 : Matrix (Fin 1) (Fin m) E).map w.embedding = 0 := by
          ext i j; simp
        rw [e, Matrix.mul_zero, Matrix.zero_mul]
        rfl⟩
      smul_mem' := by
        rintro n a ⟨T, hT, h⟩
        refine ⟨n • T, fun y hy => ?_, fun w => ?_⟩
        · rw [Matrix.smul_mulVec]
          exact zsmul_mem (hT y hy) n
        · have e : (n • T).map w.embedding = n • T.map w.embedding := by
            ext i j; simp
          rw [e, Matrix.mul_smul, Matrix.smul_mul, ← h]
          rfl }
  have hg : 0 < detNorm E 1 (gS E c) := by
    rw [detNorm_gS E hc]; positivity
  obtain ⟨hd, hz, hcov⟩ := homCovolume E hE 1 m (lineLat E I) Λ' (isLattice_lineLat E hI) hΛ' (gS E c) (gC E C)
    hg (detNorm_gC E hC) L₃ (fun z => Iff.rfl)
  let e₀ : (InfinitePlace E → Fin m → ℂ) ≃ₗ[ℝ] (InfinitePlace E → Fin 1 → Fin m → ℂ) :=
    { toFun := fun z w _ l => z w l, invFun := fun z w l => z w 0 l, map_add' := fun _ _ => rfl,
      map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl,
      right_inv := fun z => by
        ext w i l
        rw [Subsingleton.elim i 0] }
  have hmp : MeasurePreserving e₀.toContinuousLinearEquiv volume volume := by
    refine measurePreserving_of_ball _ _ _ (fun x => ?_) ?_
    · simp only [pi_norm_le_iff_of_nonneg zero_le_one]
      exact ⟨fun h w l => h w 0 l, fun h w _ l => h w l⟩
    · simp [volume_pi_closedBall _ zero_le_one, ← pow_mul, mul_comm]
  refine ⟨L₃.comap (e₀.toLinearMap.restrictScalars ℤ), fun z => ?_, ?_⟩
  · have hmem : z ∈ L₃.comap (e₀.toLinearMap.restrictScalars ℤ) ↔
        ∃ T : Matrix (Fin 1) (Fin m) E, (∀ y ∈ Λ', T *ᵥ y ∈ lineLat E I) ∧
        ∀ w, Matrix.of (e₀ z w) = (Matrix.of (gS E c w))⁻¹ * T.map w.embedding * Matrix.of (gC E C w) := Iff.rfl
    rw [hmem]
    refine exists_congr fun T => and_congr Iff.rfl ⟨fun h w l => ?_, fun h w => ?_⟩
    · have h1 := congrFun (congrFun (h w) 0) l
      rw [inv_gS E hc, Matrix.smul_mul, Matrix.one_mul] at h1
      rw [Matrix.smul_mul] at h1
      exact h1
    · rw [inv_gS E hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
      ext i l
      rw [Subsingleton.elim i 0]
      exact h w l
  · have h := HasCov.of_measurePreserving (L := L₃.comap (e₀.toLinearMap.restrictScalars ℤ)) (L' := L₃)
      e₀.toContinuousLinearEquiv hmp (fun _ => Iff.rfl) ⟨hd, hz, hcov⟩
    rw [covAt_line E hE hI hc, pow_one] at h
    exact h
end GlobalTheory.SnMass.VolN.CovH
