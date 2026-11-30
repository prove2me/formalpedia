-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pg_more
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:28:21.986859+00:00
-- url     : https://prove2.me/submissions/1f9f9ab0-af6a-483f-8232-75f29604b820

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_0c.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_sameMore
import Theorems.hex_3e.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_cls
import Theorems.hex_e7.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_TT
import Theorems.hex_6e.hex_23.Thm_Formalism_BasicNotions_D7_NuFull_R_eq
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f5.hex_88.Thm_Formalism_MainNotions_Lnk_hP_eq
import Theorems.hex_96.hex_2a.Thm_Formalism_MainNotions_Lnk_sc_eq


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (hx : Fm.x1 < x) (i i' : Fm.Ix x) (p n : ℕ) :
    (G.Cand (Fm.D x i) (Fm.L x i) Fm.GK p ↔ G.Cand (Fm.D x i') (Fm.L x i') Fm.GK p) ∧
    (G.Good (Fm.Gx x i) p ((Fm.Gx x i).bs (G.stepP (Fm.D x i) p) ((Fm.D x i).R.ofNat n)) ↔
      G.Good (Fm.Gx x i') p ((Fm.Gx x i').bs (G.stepP (Fm.D x i') p) ((Fm.D x i').R.ofNat n))) ∧
    addOrderOf (G.hP (Fm.D x i) p) = addOrderOf (G.hP (Fm.D x i') p) ∧
    G.rhoB (Fm.D x i) Fm.GK (Fm.L x i).sc = G.rhoB (Fm.D x i') Fm.GK (Fm.L x i').sc :=
  pg_sameMore Fm.GK (allOf (Fm.Gx x i)) (allOf (Fm.Gx x i')) (Fm.R_eq x i i') (pg_TT i i') (pg_cls i i')
    (Fm.hP_eq x i i') (Lnk.sc_eq Fm hx i i') (Fm.bs_eq x i i') p n
end Formalism.L2.GlobalTheoryTheory.Loss
