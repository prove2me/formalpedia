-- Prove2me | solution 1 for GlobalTheory.HomCovolume.hasCov_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:43:46.979431+00:00
-- url     : https://prove2.me/submissions/a1bb1ce5-fe19-4d7a-ad8d-36864f664dad

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
import Theorems.hex_93.hex_77.Thm_GlobalTheory_HomCovolume_HasCov_of_measurePreserving
import Theorems.hex_61.hex_07.Thm_GlobalTheory_HomCovolume_measurePreserving_of_ball
import Theorems.hex_7f.hex_28.Thm_GlobalTheory_HomCovolume_exists_idealLat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]
namespace GlobalTheory.HomCovolume
theorem _root_.solution (hE : IsTotallyComplex E) {r s : ℕ} (c : Fin r × Fin s → FractionalIdeal (𝓞 E)⁰ E)
    (hc : ∀ i, c i ≠ 0) :
    ∃ L : Submodule ℤ (InfinitePlace E → Fin r → Fin s → ℂ),
      (∀ z, z ∈ L ↔ ∀ i, ∃ y ∈ c i, ∀ w, z w i.1 i.2 = w.embedding y) ∧
      HasCov volume L (∏ i, (FractionalIdeal.absNorm (c i) : ℝ) * Formalism.HermitianLatticesTheory.vInv E ^ Formalism.HermitianLatticesTheory.fDeg E) := by
  choose L hL hLc using fun i => exists_idealLat E hE (c i) (hc i)

  let e₀ : (InfinitePlace E → Fin r → Fin s → ℂ) ≃ₗ[ℝ] (Fin r × Fin s → InfinitePlace E → ℂ) :=
    { toFun := fun x i w => x w i.1 i.2
      invFun := fun y w a b => y (a, b) w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := e₀.toContinuousLinearEquiv
  have he : MeasurePreserving e volume (volume : Measure (Fin r × Fin s → InfinitePlace E → ℂ)) := by
    refine measurePreserving_of_ball _ _ e (fun x => ?_) ?_
    · change ‖fun (i : Fin r × Fin s) w => x w i.1 i.2‖ ≤ 1 ↔ ‖x‖ ≤ 1
      simp only [pi_norm_le_iff_of_nonneg zero_le_one, Prod.forall]
      constructor
      · exact fun h w a b => h a b w
      · exact fun h a b w => h w a b
    · simp only [closedBall_pi _ zero_le_one, volume_pi_pi, Pi.zero_apply, Fintype.prod_prod_type]
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm
  refine ⟨Submodule.comap ((e : (InfinitePlace E → Fin r → Fin s → ℂ) →L[ℝ] _).toLinearMap.restrictScalars ℤ)
    (Submodule.pi Set.univ L), fun z => ?_, ?_⟩
  · simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, true_implies]
    change (∀ i, (fun w => z w i.1 i.2) ∈ L i) ↔ _
    simp only [hL]
  · exact HasCov.of_measurePreserving e he (fun x => Iff.rfl) (by rw [volume_pi]; exact HasCov.pi hLc)
end GlobalTheory.HomCovolume
