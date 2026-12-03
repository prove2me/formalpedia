-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.gram_of_sesq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:11:44.144254+00:00
-- url     : https://prove2.me/submissions/c64ce96e-4cd2-4ef1-beef-6c6d9c4cf1e4

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_f1.hex_de.Thm_Formalism_FourierDecayAlt_P_Dx1_sesq_sum_left
import Theorems.hex_5a.hex_2a.Thm_Formalism_FourierDecayAlt_P_Dx1_sesq_sum_right
import Theorems.hex_29.hex_be.Thm_Formalism_FourierDecayAlt_P_Dx1_sesq_herm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Finset NumberField
open scoped ComplexConjugate Matrix ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1
noncomputable section
open Classical
namespace Formalism.FourierDecayAlt.P.Dx1
theorem _root_.solution {V : Type*} [AddCommGroup V] [Module ℂ V] (U : Submodule ℂ V) (β : V → V → ℂ)
    (hS : P5.SesqOn U β) (hN : P5.NonnegOn U β) {α : Type} (v : α → V) (hv : ∀ p, v p ∈ U) (Z : Finset α) :
    TB.PSDOn Z (fun p q => β (v p) (v q)) := by
  refine ⟨Matrix.IsHermitian.ext fun p q => ?_, fun c => ?_⟩
  · simp only [Matrix.of_apply]
    rw [sesq_herm hS hN (hv q) (hv p)]
    rfl
  · have hw : ∑ i : Z, (starRingEnd ℂ) (c i) • v i ∈ U := U.sum_mem fun i _ => U.smul_mem _ (hv i)
    have h := hN _ hw
    rw [sesq_sum_left hS Finset.univ (fun i : Z => (starRingEnd ℂ) (c i)) (fun i : Z => v i) (fun i => hv i) hw] at h
    simp only [sesq_sum_right hS Finset.univ (fun i : Z => (starRingEnd ℂ) (c i)) (fun i : Z => v i) (fun i => hv i) (hv _),
      RCLike.conj_conj, Complex.conj_conj] at h
    convert h using 1
    rw [Finsupp.sum_fintype _ _ (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.sum_fintype _ _ (by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.of_apply, RCLike.star_def]
    ring
end Formalism.FourierDecayAlt.P.Dx1
