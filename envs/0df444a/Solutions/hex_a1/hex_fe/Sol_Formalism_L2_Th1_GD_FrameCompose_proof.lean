-- Prove2me | solution 1 for Formalism.L2.Th1.GD.FrameCompose_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:25:18.733877+00:00
-- url     : https://prove2.me/submissions/45e55ef2-6e08-4498-9378-8e2ee39fb8d1

import Definitions.hex_83.hex_24.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementA
import Definitions.hex_e7.hex_5e.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_CurveJetsUnramifiedHolds
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Theorems.hex_57.hex_56.Thm_Formalism_L2_Th1_GD_JL_norm_sum_le_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Th1_GD_JL_norm_mul_le_one
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.C
open Formalism.L2.Th1.G
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral)
open JL
namespace Formalism.L2.Th1.GD
theorem _root_.solution : FrameCompose := by
  intro K _ _ m n J X _ _ _ γ D V W th0 q0 A hD hq hA hγ hG
  refine ⟨fun w x => ∑ j, D w (x.1, j) * A j x.2,
    fun x y => ∑ j, ∑ k, A j x.2 * q0 (x.1, j) (y.1, k) * A k y.2, ?_, ?_, ?_, ?_⟩
  · intro w x
    exact norm_sum_le_one _ _ fun j _ => norm_mul_le_one (hD _ _) (hA _ _)
  · intro x y
    exact norm_sum_le_one _ _ fun j _ => norm_sum_le_one _ _ fun k _ =>
      norm_mul_le_one (norm_mul_le_one (hA _ _) (hq _ _)) (hA _ _)
  · intro a i b x
    have e : ∑ w, γ (a, i) w * ∑ j, D w (b, j) * A j x =
        ∑ j, (∑ w, γ (a, i) w * D w (b, j)) * A j x := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun w _ => ?_
      rw [mul_assoc]
    change ∑ w, γ (a, i) w * ∑ j, D w (b, j) * A j x = _
    rw [e]
    simp only [hγ]
    split_ifs with h
    · rfl
    · simp
  · intro x y
    have e : ∑ w, (∑ j, D w (x.1, j) * A j x.2) * (∑ k, D w (y.1, k) * A k y.2) =
        ∑ j, ∑ k, A j x.2 * (∑ w, D w (x.1, j) * D w (y.1, k)) * A k y.2 := by
      have e1 : ∀ w, (∑ j, D w (x.1, j) * A j x.2) * (∑ k, D w (y.1, k) * A k y.2) =
          ∑ j, ∑ k, (D w (x.1, j) * A j x.2) * (D w (y.1, k) * A k y.2) := fun w =>
        Finset.sum_mul_sum _ _ _ _
      have e2 : ∀ j k, A j x.2 * (∑ w, D w (x.1, j) * D w (y.1, k)) * A k y.2 =
          ∑ w, (D w (x.1, j) * A j x.2) * (D w (y.1, k) * A k y.2) := fun j k => by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun w _ => by ring
      simp only [e1, e2]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    change ∑ w, (∑ j, D w (x.1, j) * A j x.2) * (∑ k, D w (y.1, k) * A k y.2) = _
    rw [e]
    simp only [hG, Finset.mul_sum]
    split_ifs with h
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    · rw [zero_add]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      ring
end Formalism.L2.Th1.GD
