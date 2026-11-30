-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.ptH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:10:31.36846+00:00
-- url     : https://prove2.me/submissions/232cc431-1699-4707-a309-49d9e3fac4b9

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_6c.hex_8a.Thm_Formalism_MainNotions_Lnk_numN_at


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
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution {x : ℝ} (hx : Fm.x1 < x) (h3 : 3 ≤ x) (i : Fm.Ix x) : PtH (Fm.Gx x i) Fm.GK Fm.Cr :=
  ⟨Fm.fills x hx i, Fm.supp_sat x hx i, Fm.drop_iff x hx i, Fm.GK_nonneg, (Fm.ex x hx i).kapI_def, Fm.one_le_Cr,
    Lnk.numN_at (Fm.params x hx i) (Fm.sizes x hx i) (by rw [Fm.L_x x i hx]; exact h3)⟩
end Formalism.L2.GlobalTheoryTheory.Loss
