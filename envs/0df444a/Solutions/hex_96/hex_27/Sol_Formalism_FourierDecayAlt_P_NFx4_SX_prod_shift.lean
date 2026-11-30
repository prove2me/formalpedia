-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.prod_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:39:54.787782+00:00
-- url     : https://prove2.me/submissions/713845eb-2aef-47a5-bcda-020c3d3c6729

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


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
theorem _root_.solution {l j : ℕ} {τ π : M.Ty P} (h : ∀ i ∈ Icc 1 (P.k - 1), i ≠ l → i ≠ j → M.rho P π i = M.rho P τ i)
    (Y : ℂ) : ∏ i ∈ ((Icc 1 (P.k - 1)).erase l).erase j, (Y + (M.rho P π i : ℂ)) =
      ∏ i ∈ ((Icc 1 (P.k - 1)).erase l).erase j, (Y + (M.rho P τ i : ℂ)) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [Finset.mem_erase] at hi
  rw [h i hi.2.2 hi.2.1 hi.1]
end Formalism.FourierDecayAlt.P.NFx4.SX
