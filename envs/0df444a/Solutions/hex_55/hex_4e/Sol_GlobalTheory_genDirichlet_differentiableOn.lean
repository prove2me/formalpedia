-- Prove2me | solution 1 for GlobalTheory.genDirichlet_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:18:30.696377+00:00
-- url     : https://prove2.me/submissions/1ab21702-ff5f-4062-893b-ee343f498131

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandauSummableOfExpDirichletSeriesEntire
import Definitions.hex_dd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenDirichletHasSumIteratedDeriv
import Theorems.hex_3b.hex_a3.Thm_GlobalTheory_genDirichlet_term_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Classical Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι : Type} (a l : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i, 0 ≤ l i) (s : ℝ)
    (hs : ∀ y : ℝ, s < y → Summable (fun i => a i * Real.exp (-(l i) * y))) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' i, (a i : ℂ) * Complex.exp (-(l i : ℂ) * z))
      {z : ℂ | s < z.re} := by
  intro z hz
  have hz' : s < z.re := hz
  have hU : IsOpen {w : ℂ | (s + z.re) / 2 < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableOn ℂ (fun z : ℂ => ∑' i, (a i : ℂ) * Complex.exp (-(l i : ℂ) * z))
      {w : ℂ | (s + z.re) / 2 < w.re} :=
    Complex.differentiableOn_tsum_of_summable_norm (hs ((s + z.re) / 2) (by linarith)) (fun i => by fun_prop) hU
      (fun i w hw => by
        have hw' : (s + z.re) / 2 < w.re := hw
        rw [genDirichlet_term_norm _ _ (ha i)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hl i])) (ha i))
  exact (hD.differentiableAt (hU.mem_nhds (show (s + z.re) / 2 < z.re by linarith))).differentiableWithinAt
end GlobalTheory
