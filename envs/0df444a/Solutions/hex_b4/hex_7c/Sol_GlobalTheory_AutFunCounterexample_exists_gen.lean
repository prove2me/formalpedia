-- Prove2me | solution 1 for GlobalTheory.AutFunCounterexample.exists_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:10.180049+00:00
-- url     : https://prove2.me/submissions/2917eeeb-486d-4906-934d-463251ef3e44

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_36.hex_30.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EmbRelExistsUnique
import Theorems.hex_ef.hex_57.Thm_GlobalTheory_AutFunCounterexample_ext_unitary
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_AutFunCounterexample_ext_mul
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AutFunCounterexample
open Matrix Formalism.UG
variable {D : D7}
namespace GlobalTheory.AutFunCounterexample
theorem _root_.solution {F E R : Type} [Field F] [Field E] [Algebra F E] [CommRing R] [Algebra F R] (σ : E →ₐ[F] E)
    {n r : ℕ} (J : Matrix (Fin n) (Fin n) E) (G : Matrix (Fin r) (Fin r) E) (P : Matrix (Fin n) (Fin r) E)
    (Gi : Matrix (Fin r) (Fin r) E) (hGi : G * Gi = 1) (hGi' : Gi * G = 1)
    (hG : cT (σ : E →+* E) P * J * P = G) (hJ : cT (σ : E →+* E) J = J) (hGh : cT (σ : E →+* E) G = G)
    (hP : cT (σ : E →+* E) (cT (σ : E →+* E) P) = P) (h : HR R σ G) :
    ∃ g : HR R σ J, g.1.1 * P.map (inclR (F := F) R) = P.map (inclR (F := F) R) * h.1.1 ∧
      ∀ x : Fin n → E, (cT (σ : E →+* E) P * J).mulVec x = 0 →
        g.1.1.mulVec (fun i => inclR (F := F) R (x i)) = fun i => inclR (F := F) R (x i) := by
  set φ : E →+* R ⊗[F] E := inclR (F := F) R
  set Q := Gi * (cT (σ : E →+* E) P * J) with hQ
  have q3 : Q * P = 1 := by rw [hQ, Matrix.mul_assoc, hG, hGi']
  have q2 : cT (σ : E →+* E) P * J = G * Q := by rw [hQ, ← Matrix.mul_assoc, hGi, Matrix.one_mul]
  have q1 : J * P = cT (σ : E →+* E) Q * G := by
    have := congrArg (cT (σ : E →+* E)) q2
    rwa [cT_mul, cT_mul, hJ, hP, hGh] at this
  have m3 : Q.map φ * P.map φ = 1 := by
    rw [← Matrix.map_mul, q3, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨⟨⟨1 + P.map φ * (h.1.1 - 1) * Q.map φ, 1 + P.map φ * (h.1.inv - 1) * Q.map φ,
    ext_mul _ _ m3 _ _ h.1.val_inv, ext_mul _ _ m3 _ _ h.1.inv_val⟩, ?_⟩, ?_, ?_⟩
  · refine ext_unitary (sigR R σ) (J.map φ) (G.map φ) _ _ ?_ ?_ m3 _ h.2
    · rw [cT_map_gen, ← Matrix.map_mul, ← Matrix.map_mul, q1]
    · rw [cT_map_gen, ← Matrix.map_mul, ← Matrix.map_mul, q2]
  · show (1 + P.map φ * (h.1.1 - 1) * Q.map φ) * P.map φ = _
    rw [Matrix.add_mul, Matrix.mul_assoc, m3, Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, add_sub_cancel]
  · intro x hx
    show (1 + P.map φ * (h.1.1 - 1) * Q.map φ).mulVec _ = _
    have : (Q.map φ).mulVec (fun i => φ (x i)) = 0 := by
      funext i
      have h0 : Q.mulVec x = 0 := by rw [hQ, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
      have := RingHom.map_mulVec φ Q x i
      rw [h0] at this
      simpa [Function.comp_def] using this.symm
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero, add_zero]
end GlobalTheory.AutFunCounterexample
