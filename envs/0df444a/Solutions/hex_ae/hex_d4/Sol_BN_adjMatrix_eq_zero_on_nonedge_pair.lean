-- Prove2me | solution 1 for BN.adjMatrix_eq_zero_on_nonedge_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:08.676058+00:00
-- url     : https://prove2.me/submissions/34d49fbf-e3f1-43c0-aa82-3b5522a795c3

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace BN
theorem _root_.solution {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j)
    {a b : V} (ha : a ∈ ({i, j} : Finset V)) (hb : b ∈ ({i, j} : Finset V)) :
    G.adjMatrix ℝ a b = 0 := by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs with hab
  · exfalso
    have habne : a ≠ b := hab.ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact habne rfl
    · exact hna hab
    · exact hna hab.symm
    · exact habne rfl
  · rfl
end BN
