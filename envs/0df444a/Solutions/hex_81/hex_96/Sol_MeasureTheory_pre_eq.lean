-- Prove2me | solution 1 for MeasureTheory.pre_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T07:39:56.324012+00:00
-- url     : https://prove2.me/submissions/4f23a9c0-047e-4082-aaab-4e51dc519f39

module
public import Definitions.hex_ec.hex_20.Def_AddUN_InitialCylinder
public import Definitions.hex_33.hex_7f.Def_AddUN_Statements
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Definitions.hex_3e.hex_6b.Def_AddUN_Uniformity
public import Theorems.hex_55.hex_19.Thm_MeasureTheory_length_revPrefix
public import Theorems.hex_de.hex_8a.Thm_MeasureTheory_flip_apply_self
public import Theorems.hex_1a.hex_f3.Thm_MeasureTheory_flip_flip
attribute [local simp] MeasureTheory.flip_apply_self
attribute [local simp] MeasureTheory.flip_flip


attribute [local simp] MeasureTheory.length_revPrefix

set_option autoImplicit false
@[expose] public section
public section
open Set Filter Topology Cardinal MeasureTheory IdealInvariant
open scoped ENNReal
open MeasureTheory
variable (μ : Measure (ℕ → Bool)) [IsFiniteMeasure μ] [NullSingletonClass μ]
namespace MeasureTheory
theorem _root_.solution (x : ℕ → Bool) (n : ℕ) : pre μ x n = revPrefix (split μ x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pre, revPrefix, split, ih]
end MeasureTheory
