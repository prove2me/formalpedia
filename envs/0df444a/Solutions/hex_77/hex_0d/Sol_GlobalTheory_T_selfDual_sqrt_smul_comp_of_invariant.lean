-- Prove2me | solution 1 for GlobalTheory.T.selfDual_sqrt_smul_comp_of_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:34:28.426597+00:00
-- url     : https://prove2.me/submissions/f2a1ecba-27dc-496a-a19a-aa99d66cf129

import Mathlib
import Definitions.hex_7d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualCompSelfAdjoint
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_59.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualCompSelfAdjointStatement
import Theorems.hex_53.hex_2a.Thm_GlobalTheory_GaugeEx_selfDual_comp_selfAdjoint


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V : Type) [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [T2Space V] [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V] (μ : Measure V) (χ : V → V → ℂ) (T : V ≃ₜ V) (δ : ℝ≥0), δ ≠ 0 → μ = δ • μ.map T → (∀ x y, χ x (T y) = χ (T x) y) → SelfDual μ χ → SelfDual (NNReal.sqrt δ • μ) (fun x y => χ x (T y)) := by
  first | exact @GlobalTheory.GaugeEx.selfDual_comp_selfAdjoint | exact GlobalTheory.GaugeEx.selfDual_comp_selfAdjoint | (intros; apply GlobalTheory.GaugeEx.selfDual_comp_selfAdjoint <;> assumption)
end _root_.GlobalTheory.T
