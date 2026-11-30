-- Prove2me | solution 1 for GlobalTheory.GaugeEx.modu_basic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:55:32.5429+00:00
-- url     : https://prove2.me/submissions/201803f4-0257-4b4c-a396-332acea3287f

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Theorems.hex_a7.hex_d4.Thm_GlobalTheory_GaugeEx_continuous_distribHaarChar_units
import Theorems.hex_55.hex_5a.Thm_GlobalTheory_GaugeEx_modu_units

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx Filter
open scoped TensorProduct NNReal ENNReal Pointwise
open GlobalTheory GlobalTheory.GaugeEx
namespace GlobalTheory.GaugeEx
theorem _root_.solution : ∀ (S : Type) [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S] [LocallyCompactSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S], (∀ u : S, IsUnit u → 0 < modu S u ∧ ∀ ν : Measure S, ν.IsAddHaarMeasure → ν = modu S u • ν.map (fun z => u * z)) ∧ (∀ u w : S, IsUnit u → IsUnit w → modu S (u * w) = modu S u * modu S w) ∧ modu S 1 = 1 ∧ (IsOpenUnits S → ContinuousOn (modu S) {u | IsUnit u}) := by
  intro S _ _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    rw [modu_units]
    refine ⟨distribHaarChar_pos, fun ν hν => ?_⟩
    ext s hs
    have e : (fun z : S => (u : S) * z) ⁻¹' s = u⁻¹ • s := by
      ext z
      rw [Set.mem_inv_smul_set_iff]; rfl
    rw [Measure.smul_apply, Measure.map_apply (measurable_const_mul _) hs, e, ENNReal.smul_def,
      smul_eq_mul, distribHaarChar_mul, smul_inv_smul]
  · rintro _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
    rw [← Units.val_mul, modu_units, modu_units, modu_units, map_mul]
  · rw [← Units.val_one, modu_units, map_one]
  · intro hS
    rintro _ ⟨u, rfl⟩
    have hoe : IsOpenEmbedding (Units.val : Sˣ → S) := IsOpenUnits.isOpenEmbedding_unitsVal
    refine ContinuousAt.continuousWithinAt ?_
    rw [← hoe.continuousAt_iff]
    have : modu S ∘ Units.val = fun u : Sˣ => distribHaarChar S u := funext (modu_units S)
    rw [this]
    exact (continuous_distribHaarChar_units S).continuousAt
end GlobalTheory.GaugeEx
