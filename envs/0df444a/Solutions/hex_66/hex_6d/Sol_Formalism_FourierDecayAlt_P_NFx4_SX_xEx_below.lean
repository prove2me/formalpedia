-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.xEx_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:09:56.261746+00:00
-- url     : https://prove2.me/submissions/205008aa-d2e5-44e8-8e63-8bea719b78a6

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_33.hex_09.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_rho_up
import Theorems.hex_aa.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_rho_up
import Theorems.hex_04.hex_e5.Thm_Formalism_FourierDecayAlt_P_Mx7_rho_up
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
theorem _root_.solution {l : ℕ} {τ ρ : M.Ty P} (h : M.Up P l τ ρ) (Y : ℂ) :
    M.xEx P {l} τ Y = ∏ i ∈ (Icc 1 (P.k - 1)).erase l, (Y + (M.rho P ρ i : ℂ)) := by
  unfold M.xEx; rw [Finset.sdiff_singleton_eq_erase]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_erase] at hi; rw [rho_up h hi.2, if_neg hi.1, add_zero]
end Formalism.FourierDecayAlt.P.NFx4.SX
