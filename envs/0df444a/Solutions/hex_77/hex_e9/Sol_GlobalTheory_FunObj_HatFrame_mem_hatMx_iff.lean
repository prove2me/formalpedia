-- Prove2me | solution 1 for GlobalTheory.FunObj.HatFrame.mem_hatMx_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:39:25.937718+00:00
-- url     : https://prove2.me/submissions/4d8f9508-22c6-4fa4-a835-77fbabd18bfa

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.HatFrame
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FunObj.HatFrame
theorem _root_.solution (D : D7) {m n : ℕ} (M : Submodule (𝓞 D.host.E) (Matrix (Fin m) (Fin n) D.host.E)) (z : Mx D m n) :
    z ∈ GlobalTheory.ChiGrid.hatMx M ↔ (∀ i j, infPart D (z i j) = 0) ∧ z.map (toEAf D) ∈ genGrp D.host.F M := by
  have h1 : ∀ z ∈ GlobalTheory.ChiGrid.hatMx M, (∀ i j, infPart D (z i j) = 0) ∧ z.map (toEAf D) ∈ genGrp D.host.F M := by
    intro z hz
    induction hz using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨α, hα, x, hx, rfl⟩ := hw
      refine ⟨fun i j => ?_, AddSubgroup.subset_closure ⟨α, hα, x, hx, rfl⟩⟩
      show (0 : Ainf D.host.F) ⊗ₜ[D.host.F] x i j = 0
      exact TensorProduct.zero_tmul _ _
    | zero =>
      refine ⟨fun i j => RingHom.map_zero _, ?_⟩
      rw [Matrix.map_zero _ (RingHom.map_zero _)]; exact zero_mem _
    | add a b _ _ ha hb =>
      refine ⟨fun i j => ?_, ?_⟩
      · rw [Matrix.add_apply, RingHom.map_add, ha.1, hb.1, add_zero]
      · rw [Matrix.map_add _ (RingHom.map_add _)]; exact add_mem ha.2 hb.2
    | neg a _ ha =>
      refine ⟨fun i j => ?_, ?_⟩
      · rw [Matrix.neg_apply, RingHom.map_neg, ha.1, neg_zero]
      · rw [Matrix.map_neg _ (RingHom.map_neg _)]; exact neg_mem ha.2
  have h2 : ∀ w ∈ genGrp D.host.F M, ∃ z ∈ GlobalTheory.ChiGrid.hatMx M, z.map (toEAf D) = w := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨α, hα, x, hx, rfl⟩ := hw
      exact ⟨_, AddSubgroup.subset_closure ⟨α, hα, x, hx, rfl⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, Matrix.map_zero _ (RingHom.map_zero _)⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ha, rfl⟩ := ha
      obtain ⟨b', hb, rfl⟩ := hb
      exact ⟨a' + b', add_mem ha hb, Matrix.map_add _ (RingHom.map_add _) _ _⟩
    | neg a _ ha =>
      obtain ⟨a', ha, rfl⟩ := ha
      exact ⟨-a', neg_mem ha, Matrix.map_neg _ (RingHom.map_neg _) _⟩
  refine ⟨h1 z, fun h => ?_⟩
  obtain ⟨z', hz', e⟩ := h2 _ h.2
  have : z' = z := by
    ext i j
    refine GlobalTheory.FunObj.ae_ext (by rw [(h1 z' hz').1, h.1]) fun Q => ?_
    rw [show toEAf D (z' i j) = toEAf D (z i j) from congrFun (congrFun e i) j]
  exact this ▸ hz'
end GlobalTheory.FunObj.HatFrame
