-- Prove2me | solution 1 for GlobalTheory.LogModel.image_ball_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:41:30.376993+00:00
-- url     : https://prove2.me/submissions/9a2c786f-6eab-46a6-8004-288c38935450

import Mathlib
import Definitions.hex_45.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBd
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalInverseQuantitativeBallStatement
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralNegLogBallBoundStatement
import Definitions.hex_a9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogBallBoundLocalChart
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open AlgebraicGeometry MeasureTheory GlobalTheory.ChernReg GlobalTheory.ShFam GlobalTheory.CxPts Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.LogModel
open Metric
namespace GlobalTheory.LogModel
theorem _root_.solution {d : ℕ} (Ψ : ReciprocityTheory.L2DbarEstimates.V d → ReciprocityTheory.L2DbarEstimates.V d) (s : Set (ReciprocityTheory.L2DbarEstimates.V d)) (L : ℝ)
    (x : ReciprocityTheory.L2DbarEstimates.V d) (ρ : ℝ) (hL : 0 ≤ L) (hs : ball x ρ ⊆ s)
    (hd : ∀ v ∈ s, HasFDerivAt Ψ (fderiv ℝ Ψ v) v) (hn : ∀ v ∈ s, ‖fderiv ℝ Ψ v‖ ≤ L) :
    Ψ '' ball x ρ ⊆ ball (Ψ x) ((L + 1) * ρ) := by
  rintro _ ⟨y, hy, rfl⟩
  have hρ : 0 < ρ := pos_of_mem_ball hy
  have h := (convex_ball x ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun v hv => (hd v (hs hv)).hasFDerivWithinAt) (fun v hv => hn v (hs hv)) (mem_ball_self hρ) hy
  rw [mem_ball, dist_eq_norm]
  have hy' : ‖y - x‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hy
  calc ‖Ψ y - Ψ x‖ ≤ L * ‖y - x‖ := h
    _ ≤ L * ρ := mul_le_mul_of_nonneg_left hy'.le hL
    _ < (L + 1) * ρ := by nlinarith
end GlobalTheory.LogModel
