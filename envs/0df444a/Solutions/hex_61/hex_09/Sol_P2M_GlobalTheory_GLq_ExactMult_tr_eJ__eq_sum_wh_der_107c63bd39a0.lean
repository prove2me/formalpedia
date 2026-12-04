-- Prove2me | solution 1 for P2M_GlobalTheory_GLq_ExactMult_tr_eJ__eq_sum_wh_der_107c63bd39a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:36:32.267456+00:00
-- url     : https://prove2.me/submissions/126ba6cc-86f7-42c3-962e-a9049f53286b

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
import Definitions.hex_87.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicClassFunBlockDiagonalEqSumDerivatives
import Definitions.hex_d8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerTail
import Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFun
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GgOneAndIsClass
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_8d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraInductionRestrictionIsClassFunction
import Definitions.hex_8b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GelfandGraevCharacterGLnNormAndReciprocityStatement
import Definitions.hex_a8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSum
import Theorems.hex_4a.hex_87.Thm_GlobalTheory_GLq_ExactMult_wh_sum
import Theorems.hex_8c.hex_22.Thm_GlobalTheory_GLq_ExactMult_wh_gg_zero
import Theorems.hex_3a.hex_36.Thm_GlobalTheory_GLq_ExactMult_isClass_der
import Theorems.hex_09.hex_a7.Thm_GlobalTheory_GLq_ExactMult_wh_hc
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_d4.hex_d4.Thm_GlobalTheory_GLm_DerClass_isClass_der
import Theorems.hex_ab.hex_88.Thm_GlobalTheory_GLm_DerTail_der_tail
import Theorems.hex_15.hex_6c.Thm_GlobalTheory_GLm_GGSum_wh_hc
import Theorems.hex_e6.hex_64.Thm_GlobalTheory_GLm_GGSum_wh_sum
import Theorems.hex_21.hex_8a.Thm_GlobalTheory_GLm_TailClass_isMirClass_tail
import Theorems.hex_e8.hex_f5.Thm_GlobalTheory_GLm_mirClass_diag1_eq_sum
import Theorems.hex_52.hex_da.Thm_GlobalTheory_GLq_GGDeg_gg_one_and_isClass
import Theorems.hex_26.hex_e1.Thm_GlobalTheory_T_gelfandGraevCharacterGLn_norm_and_reciprocity
import Theorems.hex_69.hex_60.Thm_P2M_GlobalTheory_GLm_tr_eJ__eq_wh_tail_b9296387a658


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ExactMult
open GlobalTheory.GLm
namespace GlobalTheory.GLq.ExactMult
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (ψ : AddChar (ZMod g) ℂ), ψ ≠ 1 → ∀ (N k : ℕ), 1 ≤ k →
    k < N → ∀ χ : Gn g N → ℂ, IsClass χ → tr (eJ' g N k ψ) χ =
      (∑ i ∈ Finset.range k, wh ψ (der ψ i χ) * ((g : ℂ) ^ (k - i) - (g : ℂ) ^ (k - i - 1))) +
        wh ψ (der ψ k χ) := by
  intro g _ ψ hψ N k _ hk χ hχ
  rw [tr_eJ'_eq_wh_tail g ψ N k χ hk]
  have hM : IsMirClass χ := fun p x _ _ => hχ x p
  have hF := GlobalTheory.GLm.TailClass.isMirClass_tail g ψ (k + 1) N χ (by omega) (by omega) hM
  rw [show (fun h => tail ψ (k + 1) χ (diag1 h (k + 1))) = fun h =>
      ∑ i ∈ Finset.range (k + 1), hc i (k - i) (der ψ i (tail ψ (k + 1) χ)) (gg ψ (k - i)) k h from
    funext (mirClass_diag1_eq_sum g ψ hψ k _ hF)]
  rw [wh_sum, Finset.sum_range_succ]
  have key : ∀ i, i < k + 1 → wh ψ (hc i (k - i) (der ψ i (tail ψ (k + 1) χ)) (gg ψ (k - i)) k) =
      wh ψ (der ψ i χ) * wh ψ (gg ψ (k - i)) := by
    intro i hi
    rw [GlobalTheory.GLm.DerTail.der_tail g ψ i (k + 1) N χ hi (by omega)]
    have := wh_hc ψ hψ i (k - i) (der ψ i χ) (gg ψ (k - i)) (isClass_der ψ i (by omega) χ hχ)
      (GlobalTheory.GLq.GGDeg.gg_one_and_isClass g ψ (k - i)).2
    rwa [show i + (k - i) = k by omega] at this
  rw [key k (by omega), Nat.sub_self, wh_gg_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [key i (by omega), (GlobalTheory.T.gelfandGraevCharacterGLn_norm_and_reciprocity g ψ hψ (k - i) (by omega)).1]
end GlobalTheory.GLq.ExactMult
