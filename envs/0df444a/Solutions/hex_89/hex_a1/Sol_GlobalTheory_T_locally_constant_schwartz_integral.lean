-- Prove2me | solution 1 for GlobalTheory.T.locally_constant_schwartz_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:16:53.290706+00:00
-- url     : https://prove2.me/submissions/0b3d58a9-954a-4159-825e-97c558dba6f9

import Mathlib
import Definitions.hex_b2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSchwartzIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_32.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyConstantSchwartzIntegralStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_cc.hex_80.Thm_GlobalTheory_ConeBump_integ_mem_SB_and_map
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {P Q Y : Type} [TopologicalSpace P] [CompactSpace P] [MeasurableSpace P] [OpensMeasurableSpace P]
    [TopologicalSpace Q] [T2Space Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] [TopologicalSpace Y]
    (μP : Measure P) [IsFiniteMeasure μP] (μQ : Measure Q) [IsFiniteMeasureOnCompacts μQ] (f : P → Q → Y → ℂ)
    (g : Q → ℂ) (C : Set Q), IsCompact C → IsLocallyConstant (Function.uncurry f) → (∀ p q, f p q ∈ SB Y) →
    (∀ p q, q ∉ C → f p q = 0) → Continuous g → ∀ L : (Y → ℂ) → ℂ,
    (∀ a ∈ SB Y, ∀ a' ∈ SB Y, L (a + a') = L a + L a') → (∀ (c : ℂ), ∀ a ∈ SB Y, L (c • a) = c * L a) →
    (fun y => ∫ p, ∫ q, f p q y * g q ∂μQ ∂μP) ∈ SB Y ∧
      L (fun y => ∫ p, ∫ q, f p q y * g q ∂μQ ∂μP) = ∫ p, ∫ q, L (f p q) * g q ∂μQ ∂μP := by
  first | exact @GlobalTheory.ConeBump.integ_mem_SB_and_map | exact GlobalTheory.ConeBump.integ_mem_SB_and_map | (intros; apply GlobalTheory.ConeBump.integ_mem_SB_and_map <;> assumption)
end _root_.GlobalTheory.T
