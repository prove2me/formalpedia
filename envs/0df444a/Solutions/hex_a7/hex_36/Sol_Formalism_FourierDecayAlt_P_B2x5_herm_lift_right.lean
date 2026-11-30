-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.B2x5.herm_lift_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T17:05:18.934795+00:00
-- url     : https://prove2.me/submissions/4ed51038-81d6-464a-a635-4977c5dcb5ea

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Theorems.hex_c9.hex_6d.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_split
import Theorems.hex_44.hex_1e.Thm_Formalism_FourierDecayAlt_P_B2x5_lifted_vector_first
import Theorems.hex_37.hex_c4.Thm_Formalism_FourierDecayAlt_P_B2x5_lift_iL
import Theorems.hex_ef.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x5_res_lift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace Formalism.FourierDecayAlt.P.B2x5
theorem _root_.solution (k r' : ℕ) (u : Fin (2 * (1 + r') + k + 1) → ℂ) (y : Fin (2 * r' + k + 1) → ℂ) :
    herm (Hpk k (1 + r')) u (liftVec k 1 r' y) = herm (Hpk k r') (res k r' u) y := by
  rw [herm_split, lifted_vector_first, lift_iL, res_lift]
  simp
end Formalism.FourierDecayAlt.P.B2x5
