-- Prove2me | solution 1 for RMT.frobeniusNormSq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:57:28.336706+00:00
-- url     : https://prove2.me/submissions/3bf136b5-eb87-40b4-ae12-76a670cc6a96

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
omit [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {n : ℕ} :
    HansonWright.frobeniusNormSq (1 : Matrix (Fin n) (Fin n) ℝ) = n := by
  classical
  unfold HansonWright.frobeniusNormSq
  calc
    ∑ i, ∑ j, ((1 : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2
        = ∑ i, ((1 : Matrix (Fin n) (Fin n) ℝ) i i) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_eq_single i
            (fun j _ hji => by simp [Matrix.one_apply_ne hji.symm])
            (fun hi => (hi (Finset.mem_univ i)).elim)
    _ = ∑ _i : Fin n, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          simp
    _ = n := by simp
end RMT
