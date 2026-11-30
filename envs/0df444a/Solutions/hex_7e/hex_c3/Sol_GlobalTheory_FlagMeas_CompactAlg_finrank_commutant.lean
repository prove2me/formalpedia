-- Prove2me | solution 1 for GlobalTheory.FlagMeas.CompactAlg.finrank_commutant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:11:44.515136+00:00
-- url     : https://prove2.me/submissions/455b5eb2-4a5d-467e-b68a-79e4bc7625ad

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_dd.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebrasMaxCompactAndLeviInter
import Theorems.hex_12.hex_52.Thm_GlobalTheory_FlagMeas_CompactAlg_trace_mulLeftRight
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
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.CompactAlg
variable {n : ℕ}
namespace GlobalTheory.FlagMeas.CompactAlg
theorem _root_.solution {κ : Type} [Fintype κ] (J : Matrix (Fin n) (Fin n) ℂ) (hJ : J * J = 1)
    (e : κ → Matrix (Fin n) (Fin n) ℂ) (he : CompleteOrthogonalIdempotents e)
    (hσ : ∀ k, ∃ l, J * e k * J = e l) :
    (Module.finrank ℂ (commutant J e) : ℂ) = (1 / 2 : ℂ) * ∑ k, ((e k).trace ^ 2 + (J * e k).trace ^ 2) := by
  classical
  let π : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (1 / 2 : ℂ) • ∑ k, (LinearMap.mulLeftRight ℂ (e k, e k) + LinearMap.mulLeftRight ℂ (J * e k, e k * J))
  have hπ : ∀ X, π X = (1 / 2 : ℂ) • ((∑ k, e k * X * e k) + J * (∑ k, e k * X * e k) * J) := by
    intro X
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.mulLeftRight_apply,
      Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hJJ : ∀ X : Matrix (Fin n) (Fin n) ℂ, J * (J * X) = X := fun X => by rw [← mul_assoc, hJ, one_mul]
  have hD : ∀ X l, e l * (∑ k, e k * X * e k) = (∑ k, e k * X * e k) * e l := by
    intro X l
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single l, Finset.sum_eq_single l]
    · rw [← mul_assoc, ← mul_assoc, (he.idem l).eq, mul_assoc _ (e l), (he.idem l).eq]
    · intro k _ hk
      rw [mul_assoc, he.ortho hk, mul_zero]
    · simp
    · intro k _ hk
      rw [← mul_assoc, ← mul_assoc, he.ortho (Ne.symm hk), zero_mul, zero_mul]
    · simp
  have hP : LinearMap.IsProj (commutant J e) π := by
    constructor
    · intro X
      rw [hπ]
      refine Submodule.smul_mem _ _ ⟨?_, fun k => ?_⟩
      · simp only [mul_add, add_mul, mul_assoc, hJJ, hJ, mul_one]
        rw [add_comm]
      · obtain ⟨l, hl⟩ := hσ k
        have h1 : e k * J = J * e l := by rw [← hl]; simp only [mul_assoc, hJJ]
        have h2 : J * e k = e l * J := by rw [← hl]; simp only [mul_assoc, hJ, mul_one]
        rw [mul_add, add_mul, hD, ← mul_assoc, ← mul_assoc, h1, mul_assoc J, hD, mul_assoc _ J, h2]
        simp only [mul_assoc]
    · intro X hX
      have : ∑ k, e k * X * e k = X := by
        simp_rw [hX.2, mul_assoc, (he.idem _).eq]
        rw [← Finset.mul_sum, he.complete, mul_one]
      rw [hπ, this, hX.1, mul_assoc, hJ, mul_one]
      module
  rw [← hP.trace]
  simp only [π, map_smul, map_sum, map_add, trace_mulLeftRight, smul_eq_mul, Matrix.trace_mul_comm (e _) J, sq]
end GlobalTheory.FlagMeas.CompactAlg
