-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.OperatorRepresentations.rep_tV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:22:10.229776+00:00
-- url     : https://prove2.me/submissions/f426c92b-397b-47c7-82f7-dbaac3553389

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_e8.hex_43.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_qminor
import Theorems.hex_99.hex_ff.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_chX
import Theorems.hex_3a.hex_98.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_chY
import Theorems.hex_3f.hex_75.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_representation_capelli_two
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.OperatorRepresentations
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.OperatorRepresentations
theorem _root_.solution (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ) (p q : Fin 2) :
    Rep (tV k r z z' i D E Y p q) (fun f x => tL k r z z' i Y p q f x) := by
  fin_cases p <;> fin_cases q
  · exact rep_qminor hD id id _
  · exact (rep_chX hD z _ _).neg
  · exact (rep_chY hD z _ _).neg
  · exact (representation_capelli_two hD z _ _ _).neg
end Formalism.FourierDecayAlt.P.OperatorRepresentations
