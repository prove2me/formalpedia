-- Prove2me | solution 1 for BN.M_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:23:17.503274+00:00
-- url     : https://prove2.me/submissions/8efdc127-24f6-41a2-9b80-468795d5c50d

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Theorems.hex_75.hex_28.Thm_BN_laplacianCoeff_nonneg
import Theorems.hex_14.hex_a0.Thm_BN_IsCompletelyPositive_add
import Theorems.hex_2a.hex_10.Thm_BN_IsCompletelyPositive_smul
import Theorems.hex_d1.hex_15.Thm_BN_posSemidef_hadamard_self
import Theorems.hex_d6.hex_18.Thm_BN_posSemidef_vecMulVec_self


set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section
namespace BN
theorem _root_.solution {X : Matrix n n ℝ} (hX : X.PosSemidef) : (M X).PosSemidef := by
  unfold M
  refine (posSemidef_hadamard_self hX).add ?_
  exact posSemidef_sum _ fun i _ ↦ posSemidef_sum _ fun j _ ↦
    (posSemidef_vecMulVec_self (e i - e j)).smul (laplacianCoeff_nonneg X i j)
end BN
