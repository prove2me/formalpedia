-- Prove2me | solution 1 for SYK.GaussianChaos.multiIndicesOfDegree_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:12:48.526005+00:00
-- url     : https://prove2.me/submissions/74c1527a-74a2-4e92-9222-71a0ea5860a7

module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Theorems.hex_2c.hex_5e.Thm_SYK_GaussianChaos_mem_multiIndicesOfDegree

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace
open SYK SYK.GaussianChaos
namespace SYK.GaussianChaos
theorem _root_.solution {ι : Type*} [Fintype ι] :
    multiIndicesOfDegree (ι := ι) 0 = {0} := by
  classical
  ext α
  rw [mem_multiIndicesOfDegree, Finset.mem_singleton]
  constructor
  · intro h
    funext i
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => Nat.zero_le (α j))).mp h i (Finset.mem_univ i)
  · intro h
    subst α
    simp
end SYK.GaussianChaos
