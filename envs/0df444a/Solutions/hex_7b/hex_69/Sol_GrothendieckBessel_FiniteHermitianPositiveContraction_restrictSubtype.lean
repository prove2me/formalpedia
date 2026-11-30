-- Prove2me | solution 1 for GrothendieckBessel.FiniteHermitianPositiveContraction.restrictSubtype
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:14:10.832525+00:00
-- url     : https://prove2.me/submissions/2d2765d0-ad5a-4a34-9629-b2111355cc16

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last



set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
namespace FiniteHermitianPositiveContraction
theorem _root_.solution
    {J : Type*} {h : J → J → ℂ}
    (hh : FiniteHermitianPositiveContraction h) (S : Finset J) :
    FiniteHermitianPositiveContraction
      (fun a b : {j // j ∈ S} => h a b) := by
  classical
  constructor
  · intro j k
    exact hh.1 j k
  · intro F c
    let emb : {j // j ∈ S} ↪ J := ⟨Subtype.val, Subtype.val_injective⟩
    let cJ : J → ℂ := fun j => if hj : j ∈ S then c ⟨j, hj⟩ else 0
    have hquad := hh.2 (F.map emb) cJ
    have hsum_eq :
        (F.map emb).sum
            (fun j => (F.map emb).sum
              (fun k => cJ j * star (cJ k) * h j k)) =
          F.sum (fun j => F.sum
            (fun k => c j * star (c k) * h j k)) := by
      simp [Finset.sum_map, emb, cJ]
    have hnorm_eq :
        (F.map emb).sum (fun j => ‖cJ j‖ ^ 2) =
          F.sum (fun j => ‖c j‖ ^ 2) := by
      simp [Finset.sum_map, emb, cJ]
    constructor
    · change 0 ≤
        (F.sum (fun j => F.sum
          (fun k => c j * star (c k) * h j k))).re
      rw [← congrArg Complex.re hsum_eq]
      exact hquad.1
    · change
        (F.sum (fun j => F.sum
          (fun k => c j * star (c k) * h j k))).re ≤
        F.sum (fun j => ‖c j‖ ^ 2)
      rw [← congrArg Complex.re hsum_eq, ← hnorm_eq]
      exact hquad.2
end FiniteHermitianPositiveContraction
end GrothendieckBessel
