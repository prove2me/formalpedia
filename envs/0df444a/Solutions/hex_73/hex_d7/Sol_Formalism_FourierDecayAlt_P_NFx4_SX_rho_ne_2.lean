-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NFx4.SX.rho_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:11:29.646182+00:00
-- url     : https://prove2.me/submissions/012354dd-7cf0-445e-b861-f66c10d057dc

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution (hP : P.OK) (π : M.Ty P) {i i' : ℕ} (hi : i ∈ Icc 1 (P.k - 1)) (hi' : i' ∈ Icc 1 (P.k - 1))
    (h : i ≠ i') : M.rho P π i ≠ M.rho P π i' := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have := gap hP π hi hi' h; intro e; linarith
  · have := gap hP π hi' hi h; intro e; linarith
end Formalism.FourierDecayAlt.P.NFx4.SX
