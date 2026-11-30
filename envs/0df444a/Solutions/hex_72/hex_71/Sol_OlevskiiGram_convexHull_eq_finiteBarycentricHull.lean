-- Prove2me | solution 1 for OlevskiiGram.convexHull_eq_finiteBarycentricHull
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:09:28.303225+00:00
-- url     : https://prove2.me/submissions/34bd251e-4b6a-4537-8de6-0a2971573fc7

import Definitions.hex_a5.hex_c1.Def_Lean_Code_Definitions
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Theorems.hex_d6.hex_d0.Thm_OlevskiiGram_mem_barycentricImageSet_of_finset_convexHull

set_option autoImplicit true
noncomputable section
open scoped BigOperators MatrixOrder
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (s : Set E) :
    convexHull ℝ s = finiteBarycentricHull s := by
  classical
  ext x
  constructor
  · intro hx
    rw [convexHull_eq_union] at hx
    simp only [exists_prop, Set.mem_iUnion] at hx
    rcases hx with ⟨t, hts, hAI, hxt⟩
    have hcard : Fintype.card t ≤ Module.finrank ℝ E + 1 :=
      (hAI.card_le_finrank_succ).trans
        (Nat.succ_le_succ (Submodule.finrank_le _))
    refine Set.mem_iUnion.mpr ⟨⟨Fintype.card t, Nat.lt_succ_iff.mpr hcard⟩, ?_⟩
    exact mem_barycentricImageSet_of_finset_convexHull hts hxt
  · intro hx
    rw [finiteBarycentricHull] at hx
    rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩
    rcases hk with ⟨w, z, hw, hz, hsum⟩
    have hw' : (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 := by
      simpa [stdSimplex] using hw
    exact mem_convexHull_of_exists_fintype w z hw'.1 hw'.2 hz hsum
end OlevskiiGram
