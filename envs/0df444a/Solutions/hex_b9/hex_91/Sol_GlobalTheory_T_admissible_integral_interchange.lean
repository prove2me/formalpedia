-- Prove2me | solution 1 for GlobalTheory.T.admissible_integral_interchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:32:06.263462+00:00
-- url     : https://prove2.me/submissions/7a8f8b38-a02e-4c4b-8212-d8299b9efc24

import Mathlib
import Definitions.hex_b7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleIntegralInterchange
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_58.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleIntegralInterchangeStatement
import Theorems.hex_ad.hex_81.Thm_GlobalTheory_AdmInt_adm_integral_comm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ : Type) [Fintype κ] (S₁ S₂ : Type) [TopologicalSpace S₁] [SecondCountableTopology S₁]
    [MeasurableSpace S₁] [BorelSpace S₁] [TopologicalSpace S₂] [SecondCountableTopology S₂] [MeasurableSpace S₂] [BorelSpace S₂]
    (μ₁ : Measure S₁) (μ₂ : Measure S₂) [IsFiniteMeasure μ₁] (r : ℕ) (g : Fin r → (κ → FiniteAdeleRing (𝓞 F) F) → ℂ)
    (f : Fin r → S₁ → S₂ → SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ),
    (∀ j, g j ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) →
    (∀ j (T : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ →L[ℂ] ℂ), Continuous (fun p : S₁ × S₂ => T (f j p.1 p.2))) →
    (∀ j (m n : ℕ), ∃ c : S₂ → ℝ, Continuous c ∧ Integrable c μ₂ ∧ ∀ s t, SchwartzMap.seminorm ℂ m n (f j s t) ≤ c t) →
    ∀ L ∈ (adeleClass F).adm κ,
      L (fun y => ∫ s, ∫ t, ∑ j, pureA F (f j s t) (g j) y ∂μ₂ ∂μ₁) = ∫ s, ∫ t, L (∑ j, pureA F (f j s t) (g j)) ∂μ₂ ∂μ₁ := by
  first | exact @GlobalTheory.AdmInt.adm_integral_comm | exact GlobalTheory.AdmInt.adm_integral_comm | (intros; apply GlobalTheory.AdmInt.adm_integral_comm <;> assumption)
end _root_.GlobalTheory.T
