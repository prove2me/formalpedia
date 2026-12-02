-- Prove2me | solution 1 for Besicovitch.measure_inter_gt_of_ball_gt_of_leakage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:28.002257+00:00
-- url     : https://prove2.me/submissions/72b4105a-5402-4d5b-8321-461a07dca955

module
public import Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
public import Definitions.hex_85.hex_16.Def_Besicovitch_BPC_Extraction

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Besicovitch
namespace Besicovitch
theorem _root_.solution {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {e other ball ambient : Set X} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hball : ball ⊆ ambient)
    (hdisjoint : Disjoint ball other)
    (hdensity : ENNReal.ofReal (a + b) < μ ball)
    (hleakage : μ (ambient \ (e ∪ other)) ≤ ENNReal.ofReal b) :
    ENNReal.ofReal a < μ (e ∩ ball) := by
  have hsubset : ball ⊆ (e ∩ ball) ∪ (ambient \ (e ∪ other)) := by
    intro x hx
    by_cases hxe : x ∈ e
    · exact Or.inl ⟨hxe, hx⟩
    · refine Or.inr ⟨hball hx, ?_⟩
      rintro (hxe' | hxo)
      · exact hxe hxe'
      · exact Set.disjoint_left.1 hdisjoint hx hxo
  have hmeasure : μ ball ≤ μ (e ∩ ball) + μ (ambient \ (e ∪ other)) :=
    (measure_mono hsubset).trans (measure_union_le _ _)
  by_contra h
  have hinter : μ (e ∩ ball) ≤ ENNReal.ofReal a := le_of_not_gt h
  have hsum : μ (e ∩ ball) + μ (ambient \ (e ∪ other)) ≤
      ENNReal.ofReal a + ENNReal.ofReal b := add_le_add hinter hleakage
  have hab : ENNReal.ofReal (a + b) = ENNReal.ofReal a + ENNReal.ofReal b :=
    ENNReal.ofReal_add ha hb
  exact (not_lt_of_ge (hmeasure.trans (hsum.trans_eq hab.symm))) hdensity
end Besicovitch
