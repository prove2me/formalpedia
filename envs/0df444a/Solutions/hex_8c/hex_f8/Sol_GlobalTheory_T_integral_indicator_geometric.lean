-- Prove2me | solution 1 for GlobalTheory.T.integral_indicator_geometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:50:21.030164+00:00
-- url     : https://prove2.me/submissions/dffec12d-8e38-465b-bdad-61b873c7f38a

import Mathlib
import Definitions.hex_f3.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometric
import Mathlib
import Definitions.hex_0d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValAtOfUnder
import Definitions.hex_c0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralIndicatorGeometricStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_04.hex_8d.Thm_GlobalTheory_UnrTate_integral_indicator_shells_eq_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] {ι : Type} [Fintype ι] (o : G →* Multiplicative (ι → ℤ)), Function.Surjective o → MeasurableSet {g : G | o g = 1} → μ {g : G | o g = 1} = 1 → ∀ (a : ι → ℂ), (∀ i, a i ≠ 0) → (∀ i, ‖a i‖ < 1) → ∀ c : ι → ℤ, ∫ g, Set.indicator {g : G | ∀ i, c i ≤ Multiplicative.toAdd (o g) i} (fun g => ∏ i, a i ^ Multiplicative.toAdd (o g) i) g ∂μ = ∏ i, a i ^ c i / (1 - a i) := by
  first | exact @GlobalTheory.UnrTate.integral_indicator_shells_eq_prod | exact GlobalTheory.UnrTate.integral_indicator_shells_eq_prod | (intros; apply GlobalTheory.UnrTate.integral_indicator_shells_eq_prod <;> assumption)
end _root_.GlobalTheory.T
