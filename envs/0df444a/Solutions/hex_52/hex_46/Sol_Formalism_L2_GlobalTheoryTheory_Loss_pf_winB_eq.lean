-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_winB_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:08:58.208923+00:00
-- url     : https://prove2.me/submissions/841e2803-5b5c-4e86-8060-92f965670711

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_08.hex_49.Thm_Formalism_MainNotions_Lnk_place_over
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
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (hx : Fm.x1 < x) : Lnk.winBz Fm x i0 = G.winB (Fm.D x i0) Fm.GK (Fm.L x i0).sc := by
  obtain ⟨w, -⟩ := Lnk.place_over (Fm.D x i0) 2 Nat.prime_two
  have hLa : G.La Fm.GK (Fm.L x i0).sc = (Fm.L x i0).LaG := (Fm.fills x hx i0 w).2.2.2.2.2.2
  unfold Lnk.winBz G.winB G.Nstar
  rw [Fm.bTop_eq x hx i0, hLa, Fm.L_x x i0 hx, Fm.L_eps x i0]
end Formalism.L2.GlobalTheoryTheory.Loss
