-- Prove2me | solution 1 for GlobalTheory.FixBound.formGroupToPadicPointsDegreeOne_snd_map_eq_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:18:01.586583+00:00
-- url     : https://prove2.me/submissions/9eccecfc-cf1a-4794-9d24-1abbc24f2562

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_9e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatProductFormula
import Theorems.hex_8c.hex_81.Thm_GlobalTheory_FixBound_mulMap_inclK
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.FixBound
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.FixBound
theorem _root_.solution (G : HTGroup p) (β : G.Cˣ) (y : grp G β) (w : Fin G.m) :
    (((toP1 G β y).2 w : GL (Fin G.n) (KQ p (G.Fw w) 1)) : Matrix (Fin G.n) (Fin G.n) (KQ p (G.Fw w) 1)).map
      (mulMap (G.Fw w)) = Rw G w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) := by
  ext a b
  show mulMap (G.Fw w) (inclK p (G.Fw w) 1 (G.rho w (((y : G.Cˣ × ℚˣ).1 : G.Cˣ) : G.C) a b)) = _
  rw [mulMap_inclK]; rfl
end GlobalTheory.FixBound
