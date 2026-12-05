-- Prove2me | solution 1 for UpperTheory.Lit.Bur.BesselFrame.frameMat_es
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:23.292687+00:00
-- url     : https://prove2.me/submissions/d5ddd79f-5543-4311-b06d-feeaf2a59636

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Theorems.hex_ed.hex_20.Thm_UpperTheory_Lit_Bur_BesselFrame_frameMat_of_gt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BesselFrame
variable {m r : ℕ} (e f : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ)
    (Fa : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ) (y : Fin (2 * r + m + 1) → ℂ)
theorem solution (i) (a : Fin r) : frameMat e f Fa y i (Formalism.QuantumDeterminants.esI m r a) = f i a := by
  have := a.isLt
  have hv : (Formalism.QuantumDeterminants.esI m r a).val = 2 * r + m - a.val := rfl
  rw [frameMat_of_gt e f Fa y i _ (by omega)]
  refine congrArg (f i) (Fin.ext ?_)
  show 2 * r + m - (Formalism.QuantumDeterminants.esI m r a).val = a.val
  omega
