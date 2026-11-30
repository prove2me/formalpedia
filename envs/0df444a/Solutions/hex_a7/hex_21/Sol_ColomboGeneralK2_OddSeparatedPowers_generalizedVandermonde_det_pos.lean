-- Prove2me | solution 1 for ColomboGeneralK2.OddSeparatedPowers.generalizedVandermonde_det_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:23:23.394475+00:00
-- url     : https://prove2.me/submissions/256f46f2-31aa-47d5-b7ee-af67e16b1ed4

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Definitions.hex_71.hex_20.Def_ColomboGeneralK2_OddSeparatedPowers
import Theorems.hex_bc.hex_41.Thm_ColomboGeneralK2_OddSeparatedPowers_generalizedVandermonde_det_ne_zero
import Theorems.hex_09.hex_11.Thm_ColomboGeneralK2_OddSeparatedPowers_generalizedVandermonde_two_pow_det_pos

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open Polynomial
open ColomboGeneralK2 ColomboGeneralK2.OddSeparatedPowers
noncomputable section
namespace ColomboGeneralK2.OddSeparatedPowers
theorem _root_.solution {m : Nat} {x : Fin m → ℝ}
    {e : Fin m → Nat} (hxpos : ∀ i, 0 < x i) (hx : StrictMono x)
    (he : StrictMono e) : 0 < (generalizedVandermonde m x e).det := by
  let q : Fin m → ℝ := fun i ↦ (2 : ℝ) ^ (i : Nat)
  have hqpos : ∀ i, 0 < q i := fun i ↦ by simp [q]
  have hq : StrictMono q := by
    intro i j hij
    exact pow_lt_pow_right₀ (by norm_num) hij
  let path : ℝ → Fin m → ℝ := fun s i ↦ (1 - s) * x i + s * q i
  let f : ℝ → ℝ := fun s ↦ (generalizedVandermonde m (path s) e).det
  have hfcont : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    dsimp [f, generalizedVandermonde, path]
    fun_prop
  have hpath (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      (∀ i, 0 < path s i) ∧ StrictMono (path s) := by
    have hs0 : 0 ≤ s := hs.1
    have hs1 : s ≤ 1 := hs.2
    have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
    constructor
    · intro i
      by_cases hsZ : s = 0
      · simp [path, hsZ, hxpos i]
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsZ)
        have hleft : 0 ≤ (1 - s) * x i := mul_nonneg h1s (hxpos i).le
        have hright : 0 < s * q i := mul_pos hspos (hqpos i)
        simpa [path] using add_pos_of_nonneg_of_pos hleft hright
    · intro i j hij
      by_cases hsZ : s = 0
      · simpa [path, hsZ] using hx hij
      · have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsZ)
        have hleft : 0 ≤ (1 - s) * (x j - x i) :=
          mul_nonneg h1s (sub_nonneg.mpr (hx hij).le)
        have hright : 0 < s * (q j - q i) :=
          mul_pos hspos (sub_pos.mpr (hq hij))
        have hsum : 0 < (1 - s) * (x j - x i) + s * (q j - q i) :=
          add_pos_of_nonneg_of_pos hleft hright
        dsimp [path]
        linarith
  have hfne (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : f s ≠ 0 := by
    have hp := hpath s hs
    exact generalizedVandermonde_det_ne_zero hp.1 hp.2.injective he.injective
  have hf1 : 0 < f 1 := by
    simpa [f, path, q] using generalizedVandermonde_two_pow_det_pos he
  have hf0nonneg : 0 ≤ f 0 := by
    by_contra hneg
    have hf0neg : f 0 < 0 := lt_of_not_ge hneg
    have hzmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨hf0neg.le, hf1.le⟩
    obtain ⟨s, hs, hfs⟩ :=
      intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num) hfcont.continuousOn hzmem
    exact hfne s hs (by simpa using hfs)
  have hf0ne : f 0 ≠ 0 := hfne 0 (by simp)
  have hf0pos : 0 < f 0 := lt_of_le_of_ne hf0nonneg (Ne.symm hf0ne)
  simpa [f, path] using hf0pos
end ColomboGeneralK2.OddSeparatedPowers
