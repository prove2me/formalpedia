-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.ptM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:12:49.149295+00:00
-- url     : https://prove2.me/submissions/c278878d-582c-495f-8a34-4c556f380a08

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
import Theorems.hex_81.hex_cb.Thm_Formalism_FourierDecayAlt_TL_PT_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [Algebra ℂ A]
variable {r : ℕ}
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution (L : LevelData A r) (Y : ℂ) :
    PT r (fun s => L.Avr (Y - s)) (algebraMap ℂ A ((-1) ^ r)) ∧ PT r (fun s => L.Bvr (Y - s)) 0 := by
  obtain ⟨h0, h1⟩ := PT.prod (A := A) (-1) Y ((List.ofFn fun l => (-L.pb l, L.cb l, L.cbi l)).reverse)
  have hlen : ((List.ofFn fun l => (-L.pb l, L.cb l, L.cbi l)).reverse).length = r := by simp
  have e : ∀ s : ℂ, ((List.ofFn fun l => (-L.pb l, L.cb l, L.cbi l)).reverse.map fun x =>
      (!![algebraMap ℂ A (Y + -1 * s) + x.1, -x.2.1; x.2.2, 0] : Matrix (Fin 2) (Fin 2) A)) =
      (List.ofFn (L.Tvl (Y - s))).reverse := by
    intro s
    rw [List.map_reverse, List.map_ofFn]
    congr 2
    funext l
    simp [LevelData.Tvl, sub_eq_add_neg]
  rw [hlen] at h0 h1
  exact ⟨h0.congr (fun s => by rw [e s]; rfl) rfl, h1.congr (fun s => by rw [e s]; rfl) rfl⟩
end Formalism.FourierDecayAlt.TL
