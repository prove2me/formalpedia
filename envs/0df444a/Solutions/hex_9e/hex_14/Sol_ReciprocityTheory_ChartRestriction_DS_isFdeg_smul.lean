-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.isFdeg_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:54:31.628924+00:00
-- url     : https://prove2.me/submissions/7fcc10dd-def4-4f90-9729-ec9247428fa7

import Definitions.hex_ee.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarMirror
import Definitions.hex_47.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdegTransfer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {μ : Measure (Formalism.REAL.UJ ε)} {d c : ℝ} (hc : 0 < c)
    (hd : Formalism.MainNotions.S.IsFdeg μ σ d) : Formalism.MainNotions.S.IsFdeg (ENNReal.ofReal c • μ) σ (d / c) := by
  obtain ⟨hd0, hd⟩ := hd
  refine ⟨div_pos hd0 hc, fun v w v' w' => ?_⟩
  obtain ⟨hi, he⟩ := hd v w v' w'
  refine ⟨hi.smul_measure ENNReal.ofReal_ne_top, ?_⟩
  rw [integral_smul_measure, he, ENNReal.toReal_ofReal hc.le, Complex.real_smul,
    Complex.ofReal_div, div_div_eq_mul_div]
  ring
end ReciprocityTheory.ChartRestriction.DS
