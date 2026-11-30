-- Prove2me | solution 1 for GlobalTheory.GLp.Model.mapsToInd_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:16:52.546917+00:00
-- url     : https://prove2.me/submissions/e9323c6b-7fc2-4077-8ada-c9df3eb5ded6

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Theorems.hex_d8.hex_ce.Thm_P2M_GlobalTheory_GLp_Model_det_one__401a6c9197b2
import Theorems.hex_7b.hex_85.Thm_P2M_GlobalTheory_GLp_Model_det_two__ec130f90374a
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
noncomputable section
open GlobalTheory GlobalTheory.GLp GlobalTheory.GLp.Model
open Polynomial GlobalTheory.GLq GlobalTheory.GLp
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.GLp.Model
theorem _root_.solution (μ ν₁ ν₂ : ℚ_[g]ˣ →* ℂˣ) :
    MapsToInd (detRep 2 μ) 1 1 (detRep 1 1) ν₁ ν₂ ↔ ν₁ = μ ∧ ν₂ = μ := by
  constructor
  · rintro ⟨Λ, h0, h⟩
    have hΛ : Λ 1 ≠ 0 := fun e => h0 (by ext; simpa using e)
    have key : ∀ a d : ℚ_[g]ˣ, μ a * μ d = ν₁ a * ν₂ d := by
      intro a d
      let p : GL (Fin 2) ℚ_[g] := Matrix.GeneralLinearGroup.mkOfDetNeZero !![(a : ℚ_[g]), 0; 0, d] (by
        simp [Matrix.det_fin_two])
      have hp : Matrix.GeneralLinearGroup.det p = a * d := by ext; simp [p, Matrix.det_fin_two]
      have hs : ∀ u : ℚ_[g]ˣ, Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin 1) u) = u :=
        fun u => by ext; simp
      have := h p (Matrix.GeneralLinearGroup.scalar (Fin 1) a) (Matrix.GeneralLinearGroup.scalar (Fin 1) d)
        (fun i j hj hi => by fin_cases i <;> fin_cases j <;> simp_all [p])
        (fun i j => by fin_cases i; fin_cases j; simp [p, Formalism.MainNotions.ArithmeticCylinders.entN])
        (fun i j => by fin_cases i; fin_cases j; simp [p, Formalism.MainNotions.ArithmeticCylinders.entN]) 1
      simp only [detRep, chRep_apply, MonoidHom.comp_apply, hp, hs, MonoidHom.one_apply, Units.val_one, one_mul,
        mul_one, smul_eq_mul] at this
      have e : Λ (μ (a * d) : ℂ) = (μ (a * d) : ℂ) * Λ 1 := by
        simpa using Λ.map_smul (μ (a * d) : ℂ) 1
      rw [e] at this
      rw [← map_mul]; exact Units.ext (mul_right_cancel₀ hΛ this)
    constructor
    · ext a; have := key a 1; simp at this; rw [this]
    · ext a; have := key 1 a; simp at this; rw [this]
  · rintro ⟨rfl, h⟩
    subst h
    refine ⟨LinearMap.id, fun e => by simpa using LinearMap.congr_fun e 1, fun p x y h1 h2 h3 v => ?_⟩
    have hp : Matrix.GeneralLinearGroup.det p = Matrix.GeneralLinearGroup.det x * Matrix.GeneralLinearGroup.det y := by
      ext
      rw [det_two' p (h1 1 0 (by simp) (by simp)), Units.val_mul, det_one', det_one', h2, h3]
      simp [Formalism.MainNotions.ArithmeticCylinders.entN]
    simp [detRep, hp]
end GlobalTheory.GLp.Model
