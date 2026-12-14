-- Prove2me | solution 1 for IspAudit.Section2.ell_X2_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T08:58:27.645226+00:00
-- url     : https://prove2.me/submissions/827f2e2d-6c64-4765-8c69-57d67a86f2f2

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_0e.hex_9c.Def_IspAudit_Section2_l1
import Definitions.hex_c5.hex_15.Def_IspAudit_Section2_ell

open Polynomial Module
open scoped InnerProductSpace
open IspAudit.Section2 (l1 ell)

-- Provenance: the audited artifact anthropics/formal-math, file Minimal/Blocks.lean,
-- at commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0).  The statement and
-- the proof body are the artifact's, transcribed verbatim; the changes are the
-- namespace, the prove2.me layout, and the re-proof of the helpers.
-- --
-- This file is the proof side of the card IspAudit.Section2.ell_X2_mul_le: it imports no target, carries no
-- sorry, and every helper it uses is re-proved here.

namespace IspAudit.Section2.Sol_ell_X2_mul_le

noncomputable def wt (w : ℕ → ℝ) (p : ℂ[X]) : ℝ := ∑ j ∈ p.support, w j * ‖p.coeff j‖

theorem wt_eq_of_subset (w : ℕ → ℝ) (p : ℂ[X]) {s : Finset ℕ} (hs : p.support ⊆ s) :
    wt w p = ∑ j ∈ s, w j * ‖p.coeff j‖ := by
  refine Finset.sum_subset hs fun j _ hj => ?_
  rw [Polynomial.notMem_support_iff.1 hj, norm_zero, mul_zero]

theorem ell_eq_wt (p : ℂ[X]) : ell p = wt (fun j => (j : ℝ)) p := rfl

end IspAudit.Section2.Sol_ell_X2_mul_le

theorem solution (p : ℂ[X]) : ell (X ^ 2 * p) ≤ 2 * (l1 p + ell p) := by
  -- LP-2.7.1.1 [CASE] the support of X² * p is p.support shifted by 2
  have hsupp : (X ^ 2 * p).support ⊆ p.support.map (addLeftEmbedding 2) := by
    intro j hj
    rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hj
    split_ifs at hj with h
    · rw [Finset.mem_map]
      exact ⟨j - 2, Polynomial.mem_support_iff.2 hj, by simp [addLeftEmbedding]; omega⟩
    · exact absurd rfl hj
  -- LP-2.7.1.2 [LEM] rewrite along the support containment
  rw [IspAudit.Section2.Sol_ell_X2_mul_le.ell_eq_wt, IspAudit.Section2.Sol_ell_X2_mul_le.wt_eq_of_subset _ _ hsupp, Finset.sum_map, l1, ell, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  -- LP-2.7.1.3 [ARITH] (j+2) ≤ 2 (j+1), summed
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [addLeftEmbedding_apply, Polynomial.coeff_X_pow_mul', le_add_iff_nonneg_right, zero_le,
    ite_true, add_tsub_cancel_left]
  have := norm_nonneg (p.coeff j)
  push_cast
  nlinarith
