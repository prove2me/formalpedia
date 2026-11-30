-- Prove2me | solution 1 for GlobalTheory.SUCong.levSurj_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:07:35.92735+00:00
-- url     : https://prove2.me/submissions/f9833e1a-fdfa-44c0-84f7-b333d422ddff

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
import Theorems.hex_01.hex_7d.Thm_GlobalTheory_SUCong_levSurj_unitOne
import Theorems.hex_62.hex_4d.Thm_GlobalTheory_SUCong_levSurj_detCong
import Theorems.hex_8c.hex_76.Thm_GlobalTheory_SUCong_levSurj_skewLift
import Theorems.hex_cd.hex_c6.Thm_GlobalTheory_SUCong_levSurj_detcT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c1.hex_a1.Thm_GlobalTheory_T_hermitian_form_has_unit_vector
import Theorems.hex_7d.hex_87.Thm_GlobalTheory_T_unitary_congruence_lift_lie_element
import Theorems.hex_ae.hex_35.Thm_GlobalTheory_T_unitary_congruence_prescribed_det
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
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong
namespace GlobalTheory.SUCong
theorem _root_.solution {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (τ : R →+* R) (H H' X₀ N : Matrix n n R) (p w v t : R) (k : ℕ)
    (hτ : ∀ a, τ (τ a) = a) (hp : τ p = p) (hw : w + τ w = 1) (hv : (w - τ w) * v = 1)
    (hloc : ∀ a, τ a = a → (¬ ∃ s, a = p * s) → IsUnit a) (hnt : ¬ ∃ s, p * s = 1)
    (hH : Formalism.UG.cT τ H = H) (hHH : H * H' = 1) (hX₀ : Formalism.UG.cT τ X₀ * H + H * X₀ = p • N)
    (htr : X₀.trace = p * t) (hk : 1 ≤ k) :
    ∃ g X' D : Matrix n n R, Formalism.UG.cT τ g * H * g = H ∧ g.det = 1 ∧ g = 1 + p ^ k • X' ∧
      X' = X₀ + p • D := by
  obtain ⟨X, D₁, hX, hsk⟩ := levSurj_skewLift τ H H' X₀ N p w t hτ hw hH hHH hX₀ htr
  have hu := levSurj_unitOne τ p hτ hp hloc hnt
  obtain ⟨g₁, X₁, D₂, hg₁, hg₁e, hX₁⟩ := GlobalTheory.T.unitary_congruence_lift_lie_element τ H X p w k hτ hp hw hu hk hsk
  have htr1 : X₁.trace = p * (t + D₁.trace + D₂.trace) := by
    rw [hX₁, hX, trace_add, trace_add, trace_smul, trace_smul, htr, smul_eq_mul, smul_eq_mul]; ring
  obtain ⟨s, hs⟩ := levSurj_detCong X₁ p _ k hk htr1
  rw [← hg₁e] at hs
  obtain ⟨e, he⟩ := GlobalTheory.T.hermitian_form_has_unit_vector τ H H' p w v hτ hw hv hH hHH hloc hnt
  have hdH : IsUnit H.det := by
    have h : H.det * H'.det = 1 := by rw [← det_mul, hHH, det_one]
    exact ⟨⟨H.det, H'.det, h, by rw [mul_comm]; exact h⟩, rfl⟩
  have hdd : τ g₁.det * g₁.det = 1 := by
    have h := congrArg det hg₁
    rw [det_mul, det_mul, levSurj_detcT] at h
    apply hdH.mul_left_cancel
    linear_combination h
  obtain ⟨g₂, M, hg₂, hdet₂, hg₂e⟩ := GlobalTheory.T.unitary_congruence_prescribed_det τ H e p (τ g₁.det) (τ s) k hτ hH he
    (by rw [hτ]; exact hdd) (by rw [hs, map_add, map_one, map_mul, map_pow, hp])
  refine ⟨g₁ * g₂, X₁ + p • (g₁ * M), D₁ + D₂ + g₁ * M, ?_, ?_, ?_, ?_⟩
  · rw [Formalism.UG.cT_mul, show Formalism.UG.cT τ g₂ * Formalism.UG.cT τ g₁ * H * (g₁ * g₂) =
      Formalism.UG.cT τ g₂ * (Formalism.UG.cT τ g₁ * H * g₁) * g₂ by simp only [Matrix.mul_assoc], hg₁, hg₂]
  · rw [det_mul, hdet₂, mul_comm, hdd]
  · rw [hg₂e, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
    generalize g₁ * M = G
    rw [hg₁e, smul_add, smul_smul, ← pow_succ, add_assoc]
  · rw [hX₁, hX, smul_add, smul_add]; abel
end GlobalTheory.SUCong
