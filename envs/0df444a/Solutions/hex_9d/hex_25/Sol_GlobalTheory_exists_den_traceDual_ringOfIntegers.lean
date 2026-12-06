-- Prove2me | solution 1 for GlobalTheory.exists_den_traceDual_ringOfIntegers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:35:22.562913+00:00
-- url     : https://prove2.me/submissions/31f3cba8-d533-43fa-ae76-1ebab8aaecb4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_08.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulIntSingle
import Definitions.hex_30.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscriminantMulTraceDualIntegral
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Theorems.hex_2d.hex_a9.Thm_GlobalTheory_CurveLattice_discr_ne_zero
import Theorems.hex_df.hex_c2.Thm_GlobalTheory_IwahoriInj_Deep_neg
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_9e.hex_0c.Thm_GlobalTheory_discr_mul_isIntegral_of_traceDual
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ {F : Type} [Field F] [NumberField F], ∃ D : ℕ, 0 < D ∧ ∀ ξ : F,
      (∀ o : 𝓞 F, ∃ z : ℤ, Algebra.trace ℚ F (ξ * o) = z) → ∃ o : 𝓞 F, (D : F) * ξ = o := by
  intro F _ _
  refine ⟨(NumberField.discr F).natAbs, Int.natAbs_pos.mpr (NumberField.discr_ne_zero F), ?_⟩
  intro ξ hξ
  have hint := GlobalTheory.discr_mul_isIntegral_of_traceDual F ξ hξ
  have hint' : IsIntegral ℤ (((NumberField.discr F).natAbs : F) * ξ) := by
    rcases Int.natAbs_eq (NumberField.discr F) with h | h
    · have : ((NumberField.discr F).natAbs : F) = (NumberField.discr F : F) := by
        have h' : ((NumberField.discr F).natAbs : ℤ) = NumberField.discr F := by omega
        rw [← Int.cast_natCast, h']
      rw [this]; exact hint
    · have : ((NumberField.discr F).natAbs : F) = -(NumberField.discr F : F) := by
        have h' : ((NumberField.discr F).natAbs : ℤ) = -(NumberField.discr F) := by omega
        rw [← Int.cast_natCast, h', Int.cast_neg]
      rw [this, neg_mul]; exact hint.neg
  exact ⟨⟨_, hint'⟩, rfl⟩
end GlobalTheory
