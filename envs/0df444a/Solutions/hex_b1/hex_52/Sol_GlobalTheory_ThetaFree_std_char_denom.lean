-- Prove2me | solution 1 for GlobalTheory.ThetaFree.std_char_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:16:06.399935+00:00
-- url     : https://prove2.me/submissions/6867846e-dde0-4b31-aa56-bca4b43e5cd4

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_f0.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchAt
import Definitions.hex_65.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeakExponentialActionOnFockVectors
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_e4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevUniformBoundPeriodicStatement
import Definitions.hex_a4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicityLevelHeightBound
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativePreservesSchwartz
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_59.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormMixedEmbeddingNatMulLe
import Definitions.hex_ec.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormArchLeSupInfinite
import Definitions.hex_5c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundUnitaryAction
import Definitions.hex_5a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundCoordinates
import Definitions.hex_97.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearCoordinates
import Definitions.hex_5a.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchBoundLinearMatrix
import Definitions.hex_8d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardCharacterTrivialImpliesIntegralTrace
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaModerateGrowth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_c3.hex_0f.Thm_GlobalTheory_TraceIntStd_trace_int_of_isStd
import Theorems.hex_9d.hex_25.Thm_GlobalTheory_exists_den_traceDual_ringOfIntegers


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay GlobalTheory.ThetaDenom
open scoped TensorProduct NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.ThetaFree
namespace GlobalTheory.ThetaFree
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∃ D : ℕ, 0 < D ∧
    ∀ ξ : F, (∀ t : AF F, t.1 = 0 → (∀ v, ‖evFin F v t‖ ≤ 1) → ψ (algebraMap F (AF F) ξ * t) = 1) →
      ∃ o : 𝓞 F, (D : F) * ξ = o := by
  intro F _ _ ψ hψ
  obtain ⟨D, hD, h⟩ := GlobalTheory.exists_den_traceDual_ringOfIntegers (F := F)
  refine ⟨D, hD, fun ξ hξ => h ξ fun o => GlobalTheory.TraceIntStd.trace_int_of_isStd ψ hψ _ fun t ht0 ht1 => ?_⟩
  have e : algebraMap F (AF F) (ξ * o) * t = algebraMap F (AF F) ξ * (algebraMap F (AF F) o * t) := by
    rw [map_mul, mul_assoc]
  rw [e]
  refine hξ _ ?_ fun v => ?_
  · rw [show (algebraMap F (AF F) (o : F) * t).1 = (algebraMap F (AF F) (o : F)).1 * t.1 from rfl, ht0, mul_zero]
  · rw [map_mul, AlgHom.commutes, norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (ht1 v)
    refine Valued.toNormedField.norm_le_one_iff.2 ?_
    first
      | (rw [show algebraMap F (Fv F v) (o:F) = ((o : F) : v.adicCompletion F) from rfl, HeightOneSpectrum.valuedAdicCompletion_eq_valuation]; exact v.valuation_le_one o)
      | (rw [show algebraMap F (Fv F v) (o:F) = ((o : F) : v.adicCompletion F) from rfl, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; exact v.valuation_le_one o)
      | (exact (HeightOneSpectrum.coe_mem_adicCompletionIntegers v o))
end GlobalTheory.ThetaFree
