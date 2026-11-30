-- Prove2me | solution 1 for BN.M_smul_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:51.086612+00:00
-- url     : https://prove2.me/submissions/46cb4c29-a3aa-4c00-b2c5-0bfc96d59dfa

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_ab.hex_1c.Thm_BN_laplacianCoeff_smul_sq

set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution {c : ℝ} (hc : 0 ≤ c) (X : Matrix n n ℝ) :
    M ((c ^ 2) • X) = (c ^ 4) • M X := by
  unfold M
  have hHad : ((c ^ 2) • X) ⊙ ((c ^ 2) • X) = (c ^ 4) • (X ⊙ X) := by
    rw [smul_hadamard, hadamard_smul, smul_smul]
    ring_nf
  rw [hHad]
  have hsum :
      ∑ i, ∑ j, laplacianCoeff ((c ^ 2) • X) i j • vecMulVec (e i - e j) (e i - e j) =
        (c ^ 4) • ∑ i, ∑ j, laplacianCoeff X i j • vecMulVec (e i - e j) (e i - e j) := by
    simp_rw [laplacianCoeff_smul_sq c hc, mul_smul]
    rw [smul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [smul_sum]
  rw [hsum, ← smul_add]
end BN
