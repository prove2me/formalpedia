-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FibGr.rp_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T02:45:47.009063+00:00
-- url     : https://prove2.me/submissions/ad2f3014-0e2e-48ee-81e7-1aa6549193e6

import Mathlib
import Definitions.hex_9d.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_ResCoeff
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_4b.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubMemOfMk
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Definitions.hex_09.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAdd
import Definitions.hex_70.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormAction
import Definitions.hex_08.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormLocalOfFrame
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_87.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstant
import Definitions.hex_cb.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinates
import Definitions.hex_7e.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChart
import Definitions.hex_c0.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftCocycleMem
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_CompanionTheory_FibGr_lft_add_sub
import Theorems.hex_25.hex_5f.Thm_GlobalTheory_CompanionTheory_FibGr_lft_neg_sub
import Theorems.hex_ba.hex_0a.Thm_GlobalTheory_CompanionTheory_FibGr_lift_cocycle
import Theorems.hex_04.hex_db.Thm_GlobalTheory_CompanionTheory_DPFil_isFil_sFil
import Theorems.hex_7b.hex_bd.Thm_GlobalTheory_CompanionTheory_GrCech_res_res
import Theorems.hex_2b.hex_d1.Thm_GlobalTheory_CompanionTheory_GrForm_a_eq
import Theorems.hex_8d.hex_aa.Thm_GlobalTheory_CompanionTheory_GrForm_form_eq
import Theorems.hex_fe.hex_3e.Thm_GlobalTheory_CompanionTheory_GrForm_form_sub_mem
import Theorems.hex_22.hex_9c.Thm_GlobalTheory_CompanionTheory_GrForm_lft_add_sub
import Theorems.hex_31.hex_27.Thm_GlobalTheory_CompanionTheory_GrForm_lft_neg_sub
import Theorems.hex_f3.hex_b0.Thm_GlobalTheory_CompanionTheory_GrForm_lift_cocycle
import Theorems.hex_af.hex_e9.Thm_GlobalTheory_CompanionTheory_GrForm_rep_add
import Theorems.hex_3e.hex_f5.Thm_GlobalTheory_CompanionTheory_GrForm_rep_congr
import Theorems.hex_72.hex_7f.Thm_GlobalTheory_CompanionTheory_GrForm_rep_neg
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_CompanionTheory_GrForm_sum_wz_sub
import Theorems.hex_f9.hex_e3.Thm_GlobalTheory_CompanionTheory_GrForm_wz_mem
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FibGr
open GlobalTheory.CompanionTheory.GrForm (wz wz_mem rep_add rep_neg sum_wz_sub rep_congr a_eq form_eq form_sub_mem)
open GlobalTheory.CompanionTheory.GrCech (mulMor mulT_congr mulMor_add mulMor_mul mulMor_smul res_res pull_mk)
variable {b : Base} {L : b.Fun} {Y : Scheme.{0}} {qY : Y ⟶ Spec (CommRingCat.of b.R)} (𝔭 : Pts L qY)
namespace GlobalTheory.CompanionTheory.FibGr
theorem _root_.solution (W : Y.Opens) {d : ℕ} (t : Fin d → Γ(Y, W)) (u : Fin d → ∀ T : Thick L, T.B) (hu : IsLift 𝔭 W t u)
    (P : ObjectProperty (Thick L)) (hP : ∀ T, P T → InY 𝔭 W T) (r : ℕ) (x x' : Idx r d → Γ(Y, W))
    (c c' : HU (GF L r) P r) (hc : Rp 𝔭 (W := W) P u x c) (hc' : Rp 𝔭 (W := W) P u x' c') :
    Rp 𝔭 (W := W) P u (x + x') (c + c') ∧ Rp 𝔭 (W := W) P u (-x) (-c) := by
  have hF : IsFil (sP P) (sFil P) := GlobalTheory.CompanionTheory.DPFil.isFil_sFil P
  have hcoc := fun i {T T' : P.FullSubcategory} (φ : T ⟶ T') => lift_cocycle 𝔭 hu P hP i φ
  constructor
  · refine rep_add (fun s => ?_) hc hc'
    have := sum_wz_sub hF (fun i T => u i T.obj) hcoc (fun I : Idx r d => I.1) s
      (fun I => (show (sP P).A.obj (s.obj (Fin.last r)) from lft 𝔭 W (s.obj (Fin.last r)).obj ((x + x') I)))
      (fun I => (show (sP P).A.obj (s.obj (Fin.last r)) from lft 𝔭 W (s.obj (Fin.last r)).obj (x I)) +
        (show (sP P).A.obj (s.obj (Fin.last r)) from lft 𝔭 W (s.obj (Fin.last r)).obj (x' I)))
      (fun I => lft_add_sub 𝔭 _ (hP _ (s.obj (Fin.last r)).property) _ _)
    simpa only [mul_add, Finset.sum_add_distrib] using this
  · refine rep_neg (fun s => ?_) hc
    have := sum_wz_sub hF (fun i T => u i T.obj) hcoc (fun I : Idx r d => I.1) s
      (fun I => (show (sP P).A.obj (s.obj (Fin.last r)) from lft 𝔭 W (s.obj (Fin.last r)).obj ((-x) I)))
      (fun I => -(show (sP P).A.obj (s.obj (Fin.last r)) from lft 𝔭 W (s.obj (Fin.last r)).obj (x I)))
      (fun I => lft_neg_sub 𝔭 _ (hP _ (s.obj (Fin.last r)).property) _)
    simpa only [mul_neg, Finset.sum_neg_distrib] using this
end GlobalTheory.CompanionTheory.FibGr
