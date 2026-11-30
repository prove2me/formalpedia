-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBD.roomOffGridS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:29:21.167577+00:00
-- url     : https://prove2.me/submissions/f666ddf5-11d2-4a7f-bab0-f2245f7e5c59

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_23.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RoomOffGridSymmetric
import Theorems.hex_fe.hex_c3.Thm_Formalism_FourierDecayAlt_P_PBD_roomOffGrid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBD
open Formalism.FourierDecayAlt NumberField
namespace Formalism.FourierDecayAlt.P.PBD
theorem _root_.solution : RoomOffGridS := by
  intro E _ _ _ Wp Wq _ _ _ _ S hG hC v w m B hw hlen
  have hN : 20 ≤ S.Ntop := by
    unfold C.HidaSetting.Ntop C.Kst
    omega
  have hN' : (20 : ℝ) ≤ S.Ntop := by exact_mod_cast hN
  have hlen' : (w.length : ℝ) + m + B.card ≤ 2 * S.Ntop := by exact_mod_cast hlen
  have hgap := (hG v).1
  have h2 : (400 : ℝ) ≤ (S.Ntop : ℝ) ^ 2 := by nlinarith
  have h3 : (400 : ℝ) * S.Ntop ≤ (S.Ntop : ℝ) ^ 3 := by
    calc (400 : ℝ) * S.Ntop ≤ (S.Ntop : ℝ) ^ 2 * S.Ntop := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (S.Ntop : ℝ) ^ 3 := by ring
  have key : 10 * ((w.length : ℝ) + m + B.card + 1) ≤ S.cutHi v - S.cutLo v := by
    clear hw hC
    linarith
  exact roomOffGrid (D.parOf S v) (S.l + 1) (S.cutLo v) (S.cutHi v) (fun Y h1 h2 => hC v Y ⟨h1, h2⟩) w m B hw key
end Formalism.FourierDecayAlt.P.PBD
