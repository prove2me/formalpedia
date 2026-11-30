-- Prove2me | solution 1 for Hadamard.OrderOne.card_zerosBallFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:06:16.952973+00:00
-- url     : https://prove2.me/submissions/9fcb5e55-d391-4995-939c-3f8f3748304d

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff

set_option autoImplicit false
open scoped BigOperators
set_option linter.style.longFile 1700
open Hadamard
open Hadamard.OrderOne
open Real
namespace Hadamard.OrderOne
theorem _root_.solution {f : ℂ → ℂ} (Z : ZeroSet f)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (h_summable : Summable (fun ρ : Z.Zero => (1 : ℝ) / ‖Z.z ρ‖ ^ 2))
    (n : ℕ) :
    (zerosBallFinset Z h_z_ne_zero h_summable n).card =
      ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n} : Set Z.Zero).ncard := by
  classical
  simpa [zerosBallFinset] using
    (Set.ncard_eq_toFinset_card ({ρ : Z.Zero | ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n} : Set Z.Zero)
          (zerosBallFinite Z h_z_ne_zero h_summable n)).symm
end Hadamard.OrderOne
