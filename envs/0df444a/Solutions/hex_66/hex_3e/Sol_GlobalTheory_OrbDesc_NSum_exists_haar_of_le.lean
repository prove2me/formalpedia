-- Prove2me | solution 1 for GlobalTheory.OrbDesc.NSum.exists_haar_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:48.827954+00:00
-- url     : https://prove2.me/submissions/ee13fe5b-513e-4b60-abf8-d6d23603c3ac

import Mathlib
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_ce.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockParOpp
import Definitions.hex_d9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPartMul
import Definitions.hex_df.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumUnipotentConjEqZeroOfConstantTermZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbDesc GlobalTheory.OrbDesc.NSum
namespace GlobalTheory.OrbDesc.NSum
theorem _root_.solution (V : Type) [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [LocallyCompactSpace V] [m : MeasurableSpace V] [MeasurableAdd V] (hle : m ≤ borel V)
    (hc : ∀ C : Set V, IsCompact C → ∃ D : Set V, C ⊆ D ∧ IsCompact D ∧ MeasurableSet D) :
    ∃ μ : Measure V, μ.IsAddHaarMeasure := by
  obtain ⟨ν, h1, h2, h3⟩ : ∃ ν : @Measure V (borel V), (∀ C, IsCompact C → ν C < ⊤) ∧
      (∀ U, IsOpen U → U.Nonempty → ν U ≠ 0) ∧ ∀ (x : V) (s : Set V), ν ((fun y => x + y) ⁻¹' s) = ν s := by
    letI : MeasurableSpace V := borel V
    haveI : BorelSpace V := ⟨rfl⟩
    exact ⟨Measure.addHaar, fun C hC => hC.measure_lt_top, fun U hU hne => hU.measure_ne_zero _ hne,
      fun x s => measure_preimage_add _ x s⟩
  refine ⟨ν.trim hle, ?_⟩
  exact
    { lt_top_of_isCompact := fun C hC => by
        obtain ⟨D, hCD, hD, hDm⟩ := hc C hC
        refine (measure_mono hCD).trans_lt ?_
        rw [trim_measurableSet_eq hle hDm]
        exact h1 D hD
      map_add_left_eq_self := fun x => by
        ext s hs
        rw [Measure.map_apply (measurable_const_add x) hs, trim_measurableSet_eq hle hs,
          trim_measurableSet_eq hle (measurable_const_add x hs), h3]
      open_pos := fun U hU hne h0 => h2 U hU hne (le_antisymm (h0 ▸ le_trim hle) bot_le) }
end GlobalTheory.OrbDesc.NSum
