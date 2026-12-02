-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.nonserved_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:16:18.035137+00:00
-- url     : https://prove2.me/submissions/3e57a221-f791-4e75-bc9e-f69203cdf5a8

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_b7.hex_48.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_served_iff
import Theorems.hex_d7.hex_4a.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_drop_iff
import Theorems.hex_66.hex_ff.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pc_VV_empty
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.LFunctionChainParameters.DeficitSplitLemmas Formalism.LFunctionChainParameters.PrimeWindowSizeBounds
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (Cr C bo : ℝ)
variable {X K Cr}
variable (X K Cr)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (H : PtH X K Cr) (hT : ∀ u, ¬ InertK D (D.mem u).A.T) (p : ℕ) (hp : p ∈ PsAt L)
    (h : clAt X K p ≠ PClass.served) :
    (∀ j, gainQ X K j p = 0) ∧ G.tauP X K (G.aL L) (G.bL L) p = 0 := by
  classical
  have hd : p ∈ L.drop := by
    by_contra hc
    exact h ((pc_served_iff X K p).2 hc)
  refine ⟨fun j => ?_, ?_⟩
  · unfold gainQ
    rw [if_pos hd]
  · unfold G.tauP
    rw [if_pos (pc_VV_empty X K Cr p ((pc_drop_iff H hT hp).1 hd))]
end Formalism.L2.GlobalTheoryTheory.Loss
