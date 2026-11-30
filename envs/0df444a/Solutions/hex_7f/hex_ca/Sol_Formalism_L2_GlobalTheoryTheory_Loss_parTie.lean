-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.parTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:40:15.582753+00:00
-- url     : https://prove2.me/submissions/502b5e56-4bb3-48af-a3d4-3de7371561f3

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_bd.hex_aa.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_more
import Theorems.hex_b5.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pg_LaG
import Theorems.hex_6e.hex_23.Thm_Formalism_BasicNotions_D7_NuFull_R_eq
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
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
theorem _root_.solution (hx : Fm.x1 < x) (i : Fm.Ix x) (C bo Cb Cord : ℝ) :
    ParTie (par Fm x i0 C bo Cb Cord) (Fm.L x i) Fm.GK C bo Fm.Cr := by
  have hsc := Lnk.sc_eq Fm hx i0 i
  have hR := Fm.R_eq x i0 i
  have hrho := (pg_more hx i0 i 0 0).2.2.2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (Fm.L x i0).sc.x = _; rw [hsc]
  · show (Fm.L x i0).sc.eps = _; rw [hsc]
  · show (Fm.D x i0).R.e = _; rw [hR]
  · show ((Fm.D x i0).R.n : ℝ) = _; rw [hR]
  · show ((Fm.D x i0).R.k : ℝ) = _; rw [hR]
  · show ((Fm.D x i0).R.N (Fm.D x i0).R.m : ℝ) = _; rw [hR]
  · show ((Fm.D x i0).R.t : ℝ) = _; rw [hR]
  · show ⌈(Fm.L x i0).sc.p0 (Fm.D x i0).R.k⌉₊ = _; rw [hsc, hR]
  · show (Fm.L x i0).LaG = _; rw [pg_LaG hx i0, pg_LaG hx i, hsc]
  · show (Formalism.MainNotions.rG (Fm.L x i0).sc.eps : ℝ) = _; rw [hsc]
  · exact Fm.Sc_shared x i0 i
  · exact Fm.eta_eq x i0 i
  · exact hrho
  · show 1 / (((Fm.D x i0).R.k : ℝ) * (Fm.L x i0).sc.x ^ (Scale.A / 2)) = _; rw [hsc, hR]
  · show ((Fm.D x i0).R.k : ℝ) ^ 2 * (Fm.L x i0).sc.x ^ (3 * Scale.A) = _; rw [hsc, hR]
  · exact Fm.d_eq x i0 i
  · rfl
  · show (Fm.L x i0).sc.X' * (1 + Fm.Cr * G.rhoB (Fm.D x i0) Fm.GK (Fm.L x i0).sc) = _; rw [hrho, hsc]
  · rfl
end Formalism.L2.GlobalTheoryTheory.Loss
