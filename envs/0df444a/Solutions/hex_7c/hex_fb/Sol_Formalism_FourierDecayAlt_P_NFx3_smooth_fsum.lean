-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.smooth_fsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:15:05.878356+00:00
-- url     : https://prove2.me/submissions/e19527c4-179b-46c2-8a18-41431de9e121

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_35.hex_7f.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_add
import Theorems.hex_87.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_smul
import Theorems.hex_c5.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Matrix Finset Polynomial
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution {ι : Type*} (s : Finset ι) (a : ι → ℂ) (f : ι → Mx k r → E)
    (hf : ∀ σ, SmoothLev k r i D (f σ)) : SmoothLev k r i D (fun y => ∑ σ ∈ s, a σ • f σ y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Qx2.smooth_zero : SmoothLev k r i D (fun _ => (0 : E)))
  | insert σ s hσ ih =>
    have := Qx2.smooth_add (Qx2.smooth_smul (hf σ) (a σ)) ih
    simpa only [Finset.sum_insert hσ] using this
end Formalism.FourierDecayAlt.P.NFx3
