-- Prove2me | solution 1 for RMT.quadraticForm_one_eq_sum_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:31:27.757447+00:00
-- url     : https://prove2.me/submissions/e16865d3-bfdb-41ba-8f3e-3f17f5796db0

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
theorem _root_.solution {n : ℕ} (x : Fin n → ℝ) :
    HansonWright.quadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) x =
      ∑ i, x i ^ 2 := by
  classical
  unfold HansonWright.quadraticForm
  calc
    ∑ i, ∑ j, (1 : Matrix (Fin n) (Fin n) ℝ) i j * x i * x j
        = ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) i i * x i * x i := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_eq_single i
            (fun j _ hji => by simp [Matrix.one_apply_ne hji.symm])
            (fun hi => (hi (Finset.mem_univ i)).elim)
    _ = ∑ i, x i ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          simp [pow_two]
end RMT
