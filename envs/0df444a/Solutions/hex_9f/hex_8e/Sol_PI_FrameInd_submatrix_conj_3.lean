-- Prove2me | solution 3 for PI.FrameInd.submatrix_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:24:38.93636+00:00
-- url     : https://prove2.me/submissions/7a648163-dde2-45d9-83b0-eb97509227a5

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold W.submatrix; try unfold submatrix; first | rfl | ring | abel | norm_num | simp_all | grind)
