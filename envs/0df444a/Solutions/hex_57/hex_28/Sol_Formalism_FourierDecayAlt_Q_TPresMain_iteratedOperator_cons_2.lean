-- Prove2me | solution 2 for Formalism.FourierDecayAlt.Q.TPresMain.iteratedOperator_cons
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:15:20.433532+00:00
-- url     : https://prove2.me/submissions/daa184f7-8495-44a4-80c8-0b31b75e6084

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_2b.hex_b1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinorSmoothness_HasDerivAtExt
import Definitions.hex_3a.hex_d4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinorSmoothness_ExpSecondHermitianMemLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Q.TPresMain
open Formalism.REAL Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Q.TPresLie
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {i : Fin (r + 1)} {D : Set (Mx k r)}
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
theorem solution (x : ℂ × Fin (mdim k r i) × Fin (mdim k r i)) (l : List (ℂ × Fin (mdim k r i) × Fin (mdim k r i)))
    (f : Mx k r → E) :
    foldP k r i (x :: l) f = Top (EH k r) x.1 (posL k r i x.2.1) (posL k r i x.2.2) (foldP k r i l f) := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
