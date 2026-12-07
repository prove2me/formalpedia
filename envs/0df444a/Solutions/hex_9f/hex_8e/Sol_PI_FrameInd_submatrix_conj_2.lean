-- Prove2me | solution 2 for PI.FrameInd.submatrix_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:20:20.046662+00:00
-- url     : https://prove2.me/submissions/f5a7a74c-9572-446a-af1c-3ea3185135ff

import Definitions.hex_92.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_Counts
import Definitions.hex_69.hex_ba.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_NegativeBound
import Definitions.hex_5f.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameInduction_QBuild
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2
noncomputable section
open PI PI.FrameInd
theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] (W M : Matrix ι ι ℂ) (e : κ ≃ ι) :
    (W.submatrix id e)ᴴ * M * W.submatrix id e = (Wᴴ * M * W).submatrix e e := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
