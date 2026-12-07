-- Prove2me | solution 2 for PI.QnHermHaar.mulVecSingle
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:54:28.825621+00:00
-- url     : https://prove2.me/submissions/dbe1db5e-ce65-4d62-9ecf-47c7b4aeaa57

import Definitions.hex_a0.hex_b7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_SumFourCommVersion
import Definitions.hex_ca.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HermitianHaarMeasure_GeneralSecondMinorExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open PI PI.QnHermHaar
open Formalism.REAL Formalism.FourierDecayAlt.Q
theorem solution {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℂ) (p p' : Fin m) :
    (Q *ᵥ Pi.single p (1 : ℂ)) p' = Q p' p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
