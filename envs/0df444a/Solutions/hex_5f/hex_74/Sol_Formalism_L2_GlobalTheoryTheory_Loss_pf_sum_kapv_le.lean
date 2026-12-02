-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_sum_kapv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:44.394175+00:00
-- url     : https://prove2.me/submissions/a775b85b-3cd9-4f2b-b1cb-a791fb9ffae4

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_8c.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_Loss_sum_box_product
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_Lnk_winA
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (X : G.Inst D L) (K : G.Consts) (hWA : D.host.TT.Nonempty → (G.winA D L.sc).Nonempty)
    (hWB : D.host.TT.Nonempty → (G.winB D K L.sc).Nonempty) (h2 : G.MeanKappaBound X K)
    (p : ℕ) (hc : G.Cand D L K p) (t0 : G.HH D) (ht0 : t0 ∈ G.goodReps X p) :
    ∑ a ∈ G.box D (G.winA D L.sc), ∑ b ∈ G.box D (G.winB D K L.sc), G.kapv X K a b p t0 ≤
      ((G.box D (G.winA D L.sc)).card : ℝ) * ((G.box D (G.winB D K L.sc)).card : ℝ) *
        ((G.Nv X p t0 : ℝ) * L.sc.x ^ (-12 : ℝ)) := by
  have h := sum_box_product K hWA hWB p t0
    (fun a b => G.kapLoc X K p (addOrderOf (G.hP D p)) (G.topsPos D p t0) a b)
  have h' : ∑ a ∈ G.box D (G.winA D L.sc), ∑ b ∈ G.box D (G.winB D K L.sc), G.kapv X K a b p t0 =
      ∑ a ∈ G.box D (G.winA D L.sc), ∑ b ∈ G.box D (G.winB D K L.sc),
        (fun a b => G.kapLoc X K p (addOrderOf (G.hP D p)) (G.topsPos D p t0) a b)
          (G.wPos D p t0 a) (G.wPos D p t0 b) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => rfl
  rw [h', h]
  exact mul_le_mul_of_nonneg_left (h2 p hc t0 ht0).1 (by positivity)
end Formalism.L2.GlobalTheoryTheory.Loss
