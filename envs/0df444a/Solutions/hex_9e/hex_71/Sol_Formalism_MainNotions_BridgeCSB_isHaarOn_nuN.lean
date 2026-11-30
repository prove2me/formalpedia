-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.isHaarOn_nuN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:21:54.166221+00:00
-- url     : https://prove2.me/submissions/3607b19c-82a0-43ac-8c33-6fef2ad8a10b

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_BridgeCSB_isClosed_N
import Theorems.hex_8d.hex_bd.Thm_Formalism_MainNotions_BridgeCSB_continuous_lmulM
import Theorems.hex_13.hex_42.Thm_Formalism_MainNotions_BridgeCSB_shearMP
import Theorems.hex_30.hex_eb.Thm_Formalism_MainNotions_BridgeCSB_continuous_Ex
import Theorems.hex_dc.hex_3d.Thm_Formalism_MainNotions_BridgeCSB_Ex_mem
import Theorems.hex_e8.hex_4e.Thm_Formalism_MainNotions_BridgeCSB_Ex_surj
import Theorems.hex_87.hex_53.Thm_Formalism_MainNotions_BridgeCSB_exists_Einv
import Theorems.hex_2d.hex_cb.Thm_Formalism_MainNotions_BridgeCSB_shear_translate
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a9.hex_31.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_mem_n_mul
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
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
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : IsHaarOn (Nset k r) (nuN k r) := by
  obtain ⟨E', hE'm, hE'⟩ := exists_Einv (k := k) (r := r)
  have mEx : Measurable (Ex (k := k) (r := r)) := continuous_Ex.measurable
  have hback : (nuN k r).map E' = volume := by
    rw [nuN, Measure.map_map hE'm mEx, hE', Measure.map_id]
  refine ⟨SigmaFinite.of_map _ hE'm.aemeasurable (by rw [hback]; infer_instance), ?_, ?_, ?_⟩
  · intro h
    have h1 : (nuN k r) Set.univ = 0 := by rw [h]; rfl
    rw [nuN, Measure.map_apply mEx MeasurableSet.univ, Set.preimage_univ] at h1
    exact (Measure.measure_univ_ne_zero.2 (NeZero.ne _)) h1
  · have hm : MeasurableSet {x : Mt k r | Matrix.of x ∉ Nset k r} := isClosed_N.measurableSet.compl
    rw [nuN, Measure.map_apply mEx hm]
    have : Ex ⁻¹' {x : Mt k r | Matrix.of x ∉ Nset k r} = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact Ex_mem x
    rw [this, measure_empty]
  · intro n0 hn0
    have hsurj : ∀ x, ∃ y, Ex y = lmulM n0 (Ex x) := fun x =>
      Ex_surj (mem_n_mul hn0 (Ex_mem x))
    let T : (Ix k r → ℝ) → (Ix k r → ℝ) := fun x => E' (lmulM n0 (Ex x))
    have hT : ∀ x, Ex (T x) = lmulM n0 (Ex x) := by
      intro x
      obtain ⟨y, hy⟩ := hsurj x
      have : T x = y := by
        show E' (lmulM n0 (Ex x)) = y
        rw [← hy]; exact congrFun hE' y
      rw [this, hy]
    have hTm : Measurable T := hE'm.comp ((continuous_lmulM n0).measurable.comp mEx)
    have hmp : MeasurePreserving T volume volume :=
      shearMP (Ix k r) htI T hTm (shear_translate hn0 T hT)
    rw [nuN, Measure.map_map (continuous_lmulM n0).measurable mEx]
    have e : lmulM n0 ∘ Ex = Ex ∘ T := by funext x; exact (hT x).symm
    rw [e, ← Measure.map_map mEx hTm, hmp.map_eq]
end Formalism.MainNotions.BridgeCSB
