-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.StandardPairingDecay.bound_on_earlier_region
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:34:01.990105+00:00
-- url     : https://prove2.me/submissions/32dac55e-632c-41f1-a124-0696eee969bb

import Definitions.hex_9a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLSubOneCcle
import Definitions.hex_f5.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveDiffFormOf
import Definitions.hex_87.hex_ad.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoundOnEarlierRegion
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_1e.hex_de.Thm_Formalism_FourierDecayAlt_P_StandardPairingDecay_mDiff_ccle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.StandardPairingDecay
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.StandardPairingDecay
theorem _root_.solution : OnOldBound := by
  intro k ρ Wp Wq _ _ _ _ Bs w m
  obtain ⟨K, hK, hM⟩ := mDiff_ccle Bs w m
  refine ⟨K, hK, fun σ hσ ys => ?_⟩
  induction ys with
  | nil => intro A x c hx e; exact hM σ hσ A x c hx e
  | cons y ys ih =>
    intro A x c hx e
    exact ih A (fun e' => x (Fin.cons (e (0 : Fin ((KB.plusW ys w).length + 1))) e')) c (fun e' => hx _)
      (fun a => e a.succ)
end Formalism.FourierDecayAlt.P.StandardPairingDecay
