-- Prove2me | solution 1 for GlobalTheory.ShellMass.nonneg_of_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:13:54.949136+00:00
-- url     : https://prove2.me/submissions/daf0374f-c0c2-4bb7-9cef-0f35eabab618

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_9f.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentialsStatement
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshExtensionOffClosedSetStatement
import Definitions.hex_4f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralCutoffLogDecay

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open MeasureTheory
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ShellMass
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.ShellMass
theorem _root_.solution {V N : Set (Fin e → ℂ)} (hV : IsOpen V) (hN : volume N = 0)
    {f : (Fin e → ℂ) → ℝ} (hf : ContinuousOn f V) (h : ∀ y ∈ V, y ∉ N → 0 ≤ f y) :
    ∀ y ∈ V, 0 ≤ f y := by
  intro y hy
  by_contra hneg
  have ho : IsOpen (V ∩ f ⁻¹' Set.Iio 0) := hf.isOpen_inter_preimage hV isOpen_Iio
  have hs : V ∩ f ⁻¹' Set.Iio 0 ⊆ N := fun z hz => by
    by_contra hz'
    exact absurd (h z hz.1 hz') (not_le.2 hz.2)
  have := ho.eq_empty_of_measure_zero (measure_mono_null hs hN)
  exact (this ▸ (⟨hy, not_le.1 hneg⟩ : y ∈ V ∩ f ⁻¹' Set.Iio 0) : y ∈ (∅ : Set _))
end GlobalTheory.ShellMass
