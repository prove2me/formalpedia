-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.NO.rho_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:05:09.463603+00:00
-- url     : https://prove2.me/submissions/30f1cc09-03dd-4e25-8bd7-1234a87072bc

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_72.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx3_rho_inj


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.NO
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
namespace Formalism.FourierDecayAlt.P.NFx4.NO
theorem _root_.solution (P : M.Par) (hP : P.OK) (π : M.Ty P) {i j : ℕ} (hi : i ∈ Finset.Icc 1 (P.k - 1))
    (hj : j ∈ Finset.Icc 1 (P.k - 1)) (hij : i ≠ j) : M.rho P π i ≠ M.rho P π j := by
  rcases lt_or_gt_of_ne hij with h | h
  · exact ne_of_gt (Mx3.rho_inj P hP π i j hi hj h)
  · exact ne_of_lt (Mx3.rho_inj P hP π j i hj hi h)
end Formalism.FourierDecayAlt.P.NFx4.NO
