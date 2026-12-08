-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.CdHaarScale.Main.umat_rho
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T04:54:49.175157+00:00
-- url     : https://prove2.me/submissions/48ee69a6-f51a-4747-b0c2-7e01db7052eb

import Mathlib
import Definitions.hex_09.hex_44.Def_Formalism_PeriodIntegrals_CdHaarScale
import Definitions.hex_e4.hex_44.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HaarScaling_MapEqSelfOfIterate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Matrix
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CdHaarScale PI.UnitaryGroupMassFormula.CdHaarScale.Main
theorem solution {n : ℕ} {ε : Fin n → Bool} (π : Fin n ≃ Fin n) (hπ : ∀ i, ε (π i) = ε i)
    (a : Formalism.REAL.UJ ε) :
    PI.CdHaarScale.umat (rho π hπ a) = reindex π π (PI.CdHaarScale.umat a) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
