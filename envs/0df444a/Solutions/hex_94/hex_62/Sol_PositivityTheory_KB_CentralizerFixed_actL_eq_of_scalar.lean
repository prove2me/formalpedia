-- Prove2me | solution 1 for PositivityTheory.KB.CentralizerFixed.actL_eq_of_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:44.174365+00:00
-- url     : https://prove2.me/submissions/7c1fa800-b875-40b7-95a3-cc89dc318ad6

import Definitions.hex_f2.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_TSpan
import Definitions.hex_fc.hex_ab.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_LamSApply
import Definitions.hex_49.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ActLEqOfScalar
import Theorems.hex_db.hex_e4.Thm_PositivityTheory_KB_CentralizerFixed_mat_actL_scalar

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
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.CentralizerFixed
theorem _root_.solution (g g' : Gp L N) (c c' : InfinitePlace L → ℂ) (hc : ∀ w, c w ≠ 0)
    (hc' : ∀ w, c' w ≠ 0)
    (hg : ∀ w, ((g w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = Matrix.scalar (Fin N) (c w))
    (hg' : ∀ w, ((g' w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = Matrix.scalar (Fin N) (c' w))
    (hn : ∀ w, ‖c w‖ = ‖c' w‖) : actL g = actL g' := by
  ext1 h
  exact HS_ext fun w => by rw [mat_actL_scalar g c hc hg, mat_actL_scalar g' c' hc' hg', hn]
end PositivityTheory.KB.CentralizerFixed
