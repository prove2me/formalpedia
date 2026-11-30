-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.exists_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:34:46.804056+00:00
-- url     : https://prove2.me/submissions/bf3e4ddd-7ec5-4170-bded-1b12882e6b45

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
theorem _root_.solution {n : ℕ} (P : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ)) (d : ℕ)
    (hd : Module.finrank ℝ P = d) :
    ∃ E : Fin d → Matrix (Fin n) (Fin n) ℂ,
      (∀ i k, ((E i * (E k)ᴴ).trace).re = if i = k then 1 else 0) ∧
      P = Submodule.span ℝ (Set.range E) := by
  letI : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n × Fin n)) := InnerProductSpace.complexToReal
  let e : Matrix (Fin n) (Fin n) ℂ ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n × Fin n) :=
    { toFun := fun X => WithLp.toLp 2 fun p => X p.1 p.2
      invFun := fun v => Matrix.of fun i k => v (i, k)
      map_add' := fun X Y => by ext p; simp
      map_smul' := fun c X => by ext p; simp
      left_inv := fun X => by ext i k; simp
      right_inv := fun v => by ext p; simp }
  have hin : ∀ X Y, inner ℝ (e Y) (e X) = ((X * Yᴴ).trace).re := by
    intro X Y
    change (inner ℂ (e Y) (e X)).re = _
    congr 1
    simp [e, PiLp.inner_apply, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  let Q := P.map (e : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin n × Fin n))
  have hQ : Module.finrank ℝ Q = d := by rw [← hd]; exact LinearEquiv.finrank_map_eq e P
  let b := (stdOrthonormalBasis ℝ Q).reindex (finCongr hQ)
  refine ⟨fun i => e.symm (b i), fun i k => ?_, ?_⟩
  · rw [← hin, e.apply_symm_apply, e.apply_symm_apply]
    have := orthonormal_iff_ite.mp b.orthonormal k i
    rw [Submodule.coe_inner] at this
    rw [this]
    simp [eq_comm]
  · have h1 : Submodule.span ℝ (Set.range fun i => (b i : EuclideanSpace ℂ (Fin n × Fin n))) = Q := by
      have := congrArg (Submodule.map Q.subtype) b.toBasis.span_eq
      rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this
      simpa [Function.comp_def] using this
    have h2 : P = Q.map (e.symm : EuclideanSpace ℂ (Fin n × Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) := by
      simp only [Q]
      rw [← Submodule.map_comp]
      simp
    have h3 := congrArg (Submodule.map
      (e.symm : EuclideanSpace ℂ (Fin n × Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)) h1
    rw [Submodule.map_span, ← Set.range_comp, ← h2] at h3
    exact h3.symm
end GlobalTheory.RadicalAlg
