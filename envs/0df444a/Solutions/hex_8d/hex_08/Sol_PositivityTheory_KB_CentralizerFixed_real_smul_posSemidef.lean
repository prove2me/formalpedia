-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.real_smul_posSemidef
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:33:23.445745+00:00
-- url     : https://prove2.me/submissions/b8f7632e-0a7b-40fe-a624-bfc143a79998

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_2a.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_RealSmulPosSemidef

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
open ComplexOrder
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (h : M.PosSemidef) {a : ℝ}
    (ha : 0 ≤ a) : (a • M).PosSemidef := by
  have e : a • M = (a : ℂ) • M := by ext i j; simp [Complex.real_smul]
  rw [e]
  exact h.smul (Complex.zero_le_real.2 ha)
end PositivityTheory.KB.CentralizerFixed
