-- Prove2me | solution 1 for GlobalTheory.T.schwartz_valued_double_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:07:38.469914+00:00
-- url     : https://prove2.me/submissions/8838665c-9d05-44c4-a149-23b458d13efc

import Mathlib
import Definitions.hex_01.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedDoubleIntegral
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_6e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedDoubleIntegralStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d6.hex_c0.Thm_GlobalTheory_SchwInt_clm_iterated_integral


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
open Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α β : Type} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β] [SecondCountableTopology β]
    (μa : Measure α) (μb : Measure β) [IsFiniteMeasureOnCompacts μa] [IsFiniteMeasureOnCompacts μb] [SFinite μa] [SFinite μb]
    (g : α → β → SchwartzMap V ℂ) (hg : Continuous (Function.uncurry g))
    (C : Set (α × β)) (hC : IsCompact C) (h0 : ∀ p ∉ C, g p.1 p.2 = 0)
    (S : SchwartzMap V ℂ) (hS : ∀ y, S y = ∫ a, ∫ b, g a b y ∂μb ∂μa) (l : SchwartzMap V ℂ →L[ℂ] ℂ),
    l S = ∫ a, ∫ b, l (g a b) ∂μb ∂μa := by
  first | exact @GlobalTheory.SchwInt.clm_iterated_integral | exact GlobalTheory.SchwInt.clm_iterated_integral | (intros; apply GlobalTheory.SchwInt.clm_iterated_integral <;> assumption)
end _root_.GlobalTheory.T
