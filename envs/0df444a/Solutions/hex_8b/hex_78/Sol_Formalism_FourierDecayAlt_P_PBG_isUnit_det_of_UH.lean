-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.isUnit_det_of_UH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:46:00.029405+00:00
-- url     : https://prove2.me/submissions/f1de4678-c4c5-4284-a8d2-189dc5f7e72f

import Definitions.hex_d8.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Imports
import Definitions.hex_cf.hex_82.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RightSingleRule_PatEntryZero
import Definitions.hex_93.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeadingTermVectorIdentity
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution {n : B.Mat k r} (hn : n ∈ UH (Hpk k r)) : IsUnit n.det := by
  have hH : IsUnit (Hpk k r).det := IsUnit.of_mul_eq_one (Hpk k r).det
    (by rw [← Matrix.det_mul, Formalism.QuantumDeterminants.GBasic.Hpk_sq, Matrix.det_one])
  have h := congrArg Matrix.det (show nᴴ * Hpk k r * n = Hpk k r from hn)
  rw [Matrix.det_mul, Matrix.det_mul] at h
  have h2 : (nᴴ.det * n.det) * (Hpk k r).det = 1 * (Hpk k r).det := by
    rw [one_mul]
    linear_combination h
  have h3 := hH.mul_right_cancel h2
  exact IsUnit.of_mul_eq_one (nᴴ.det) (by rw [mul_comm]; exact h3)
end Formalism.FourierDecayAlt.P.PBG
