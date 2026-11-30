-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.etaleStein_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T08:33:19.523125+00:00
-- url     : https://prove2.me/submissions/e1f9e421-88c4-463a-8b0e-071da92751c8

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_d2.hex_fd.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_TsupportDbSubset
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Theorems.hex_74.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_inh_wdb_normSq
import Theorems.hex_1f.hex_ae.Thm_ReciprocityTheory_L2DbarEstimates_inh_wd_coord
import Theorems.hex_59.hex_e3.Thm_ReciprocityTheory_L2DbarEstimates_inh_isChart_refl
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_da.hex_f3.Thm_ReciprocityTheory_L2DbarEstimates_levi_eq_leviV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates
theorem _root_.solution (n : ℕ) :
    InhabitedStatement n := by
  refine ⟨{ z := id
            isLocalHomeomorph := (Homeomorph.refl (V n)).isLocalHomeomorph
            e := fun y => ‖y‖ ^ 2
            smooth_e := ?_
            levi_e := ?_
            isCompact_le := ?_ }⟩
  · intro e he
    have hg : ContDiff ℝ ∞ (fun y : V n => ((‖y‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℂ)
    refine hg.contDiffOn.congr fun y hy => ?_
    have h1 := chart_z_symm n id e he y hy
    simp only [id] at h1
    simp [Function.comp, h1]
  · intro x ξ
    rw [levi_eq_leviV n id _ (inh_isChart_refl n) _ x (Set.mem_univ x) ξ]
    unfold leviV
    simp only [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id]
    simp_rw [inh_wdb_normSq, inh_wd_coord]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [Complex.mul_conj]
    simp [Complex.normSq_nonneg]
  · intro a
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le (continuous_norm.pow 2) continuous_const) ?_
    refine isBounded_iff_forall_norm_le.2 ⟨max 1 a, fun x hx => ?_⟩
    simp only [Set.mem_ofPred_eq] at hx
    by_cases h : ‖x‖ ≤ 1
    · exact le_max_of_le_left h
    · push Not at h
      exact le_max_of_le_right (by nlinarith)
end ReciprocityTheory.L2DbarEstimates
