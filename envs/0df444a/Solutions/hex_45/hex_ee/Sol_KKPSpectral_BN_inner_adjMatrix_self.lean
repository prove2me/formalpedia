-- Prove2me | solution 1 for KKPSpectral.BN.inner_adjMatrix_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:07.341775+00:00
-- url     : https://prove2.me/submissions/8fff8dca-5d42-4e9d-b9ef-ef4f64e4beb5

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Definitions.hex_fb.hex_ff.Def_KKPSpectral_BN_Basic_Inner
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Theorems.hex_4b.hex_ce.Thm_KKPSpectral_BN_inner_adjMatrix_eq_trace_mul
public import Theorems.hex_24.hex_19.Thm_KKPSpectral_BN_trace_adjMatrix_mul_self

set_option autoImplicit true
@[expose] public section
public section
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
  rw [inner_adjMatrix_eq_trace_mul, trace_adjMatrix_mul_self, ← Nat.cast_sum,
    G.sum_degrees_eq_twice_card_edges]
  exact_mod_cast rfl
end BN
