-- Prove2me | solution 1 for IspAudit.Section2.norm_aeval_le_of_coeff
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-14T09:01:10.109634+00:00
-- url     : https://prove2.me/submissions/45b1a72a-df75-4c94-95d6-618229011dc5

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
-- This file is the proof side of the card IspAudit.Section2.norm_aeval_le_of_coeff: it imports no target, carries no
-- sorry, and every helper it uses is re-proved here.

namespace IspAudit.Section2.Sol_norm_aeval_le_of_coeff

theorem ell_nonneg (p : ℂ[X]) : 0 ≤ ell p :=   Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)

theorem aeval_eq_sum_supp {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (p : ℂ[X]) :
    aeval A p = ∑ j ∈ p.support, p.coeff j • A ^ j := by
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  exact Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).symm

theorem norm_pow_le_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (j : ℕ) : ‖A ^ j‖ ≤ 1 := by
  induction j with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hA).trans ih)

theorem norm_aeval_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) (hA : ‖A‖ ≤ 1) (p : ℂ[X]) : ‖aeval A p‖ ≤ l1 p := by
  rw [aeval_eq_sum_supp, l1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_pow_le_one A hA j)

end IspAudit.Section2.Sol_norm_aeval_le_of_coeff

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℂ[X]} {L : ℝ} (hp : l1 p + ell p ≤ L) (A : E →L[ℂ] E)
    (hA : ‖A‖ ≤ 1) : ‖aeval A p‖ ≤ L :=   (IspAudit.Section2.Sol_norm_aeval_le_of_coeff.norm_aeval_le A hA p).trans (by linarith [IspAudit.Section2.Sol_norm_aeval_le_of_coeff.ell_nonneg p])
