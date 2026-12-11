-- Prove2me | solution 1 for IspL2.not_ISP
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-11T13:24:23.970603+00:00
-- url     : https://prove2.me/submissions/08bb72f7-70b5-4da4-9f7f-18cb29b7b7e9

/-
Ported from github.com/anthropics/formal-math, isp-hilbert-spaces/Minimal (commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b).
Copyright (c) 2026 Anthropic, PBC. Licensed under the Apache License, Version 2.0 (see that repository's LICENSE and NOTICE).
Modified for prove2.me (Lean 4.33.1, Mathlib 0df444a3): namespace IspMinimal renamed IspL2; imports re-pointed to the
published bundles Def_IspL2_* and statements Thm_IspL2_*; ite_eq_left / ite_eq_right / dite_eq_left written as
if_pos / if_neg / dif_pos; the development's theorems renamed *_dev; modules merged into one file and unused
declarations pruned.
-/
import Definitions.hex_ef.hex_47.Def_IspL2_Statement
import Theorems.hex_50.hex_7e.Thm_IspL2_onL2
import Mathlib

section
section
namespace IspL2

-- The density step `hd` in the following proof of `ℓ2_separable` tracks the proof of
-- `HilbertBasis.dense_span` and the `lp.hasSum_single` and `lp.single_smul` steps in that of
-- `HilbertBasis.hasSum_repr_symm`, and the orthonormality step in `ℓ2_not_finiteDimensional` tracks
-- the proof of `HilbertBasis.orthonormal`, all in Mathlib,
-- Mathlib/Analysis/InnerProductSpace/l2Space.lean:
--   Copyright (c) 2022 Heather Macbeth. All rights reserved.
--   Released under Apache 2.0 license as described in the file LICENSE.
--   Authors: Heather Macbeth
theorem ℓ2_separable : TopologicalSpace.SeparableSpace L2 := by
  have hd : Dense ((Submodule.span ℂ (Set.range fun i : ℕ => (lp.single 2 i (1 : ℂ) : L2))) : Set L2) := by
    intro x
    have hs := (lp.hasSum_single (p := 2) (by simp) x).tendsto_sum_nat
    refine mem_closure_of_tendsto hs (Filter.Eventually.of_forall fun N => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have : (lp.single 2 i (x i) : L2) = (x i) • lp.single 2 i (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h := (Set.countable_range fun i : ℕ => (lp.single 2 i (1 : ℂ) : L2)).isSeparable.span (R := ℂ)
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hd.closure_eq]
  exact h.closure

theorem ℓ2_not_finiteDimensional : ¬ FiniteDimensional ℂ L2 := by
  intro h
  have ho : Orthonormal ℂ (fun i : ℕ => (lp.single 2 i (1 : ℂ) : L2)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [lp.inner_single_left, lp.single_apply, Pi.single_apply]
    split_ifs <;> simp
  exact Module.Finite.not_linearIndependent_of_infinite _ ho.linearIndependent

end IspL2

end
end

section
section
namespace IspL2
theorem not_ISP_dev : ¬ ISP := by
  intro h
  obtain ⟨T, hT⟩ := onL2
  have := ℓ2_separable
  obtain ⟨M, h1, h2, h3, h4⟩ := h L2 ℓ2_not_finiteDimensional T
  rcases hT M h1 h4 with h | h
  · exact h2 h
  · exact h3 h

end IspL2

end
end

section
open IspL2
open IspL2

theorem solution : ¬ ISP := by
  apply IspL2.not_ISP_dev <;> assumption

end
