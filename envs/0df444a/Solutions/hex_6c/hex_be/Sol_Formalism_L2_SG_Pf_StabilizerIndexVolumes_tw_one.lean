-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabilizerIndexVolumes.tw_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:39:32.625291+00:00
-- url     : https://prove2.me/submissions/12b47c87-f6cb-4068-9e2e-66ff959c0899

import Mathlib
import Definitions.hex_f5.hex_98.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBCongruence
import Definitions.hex_c4.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_SpanPerpZero
import Theorems.hex_ee.hex_8b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_tw_apply
import Theorems.hex_86.hex_9b.Thm_Formalism_L2_SG_Pf_StabilizerIndexVolumes_UU_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabilizerIndexVolumes
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
  (F : Formalism.MainNotions.S.FlagG S r T) (F' : Formalism.MainNotions.S.FlagG S r T') (L : Matrix (Fin (r + 1)) (Fin (r + 1)) E)
variable {F F' L}
variable (F F' L)
variable {F F' L}
namespace Formalism.L2.SG.Pf.StabilizerIndexVolumes
theorem _root_.solution (hL : IsUnit L.det) (hZ : IsUnit (Formalism.MainNotions.S.Zhat F F').det) (hG : IsUnit (gramOf (gg F F')).det) :
    tw F F' L hL hZ hG 1 = 1 := by
  ext v
  rw [tw_apply, Units.val_one, Pm_one hL, P'm_one hL hZ, UU_one, sL_one]
  rfl
end Formalism.L2.SG.Pf.StabilizerIndexVolumes
