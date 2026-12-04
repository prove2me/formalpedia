-- Prove2me | solution 1 for Formalism.IndefR.Eqv.Act.lift_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:46:38.443568+00:00
-- url     : https://prove2.me/submissions/43bea6fa-9bf6-4e64-af45-118683c72207

import Definitions.hex_e5.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ThFEquivOf
import Definitions.hex_e6.hex_ff.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MemBlockTriangularTwoBlockSizesOfLe
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
import Theorems.hex_c5.hex_9d.Thm_Formalism_IndefR_Eqv_Act_exists_finLift
import Theorems.hex_83.hex_1e.Thm_Formalism_IndefR_Lev_finE_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace Formalism.IndefR.Eqv.Act
theorem _root_.solution (hred : R.grp_red_R) (t : T) (g : G) : ∃ κ, IsLevelLift D.sp.X' R.βX (R.datXt t) (R.eG g) κ := by
  obtain ⟨q1, hq1⟩ := (R.B.R t).act_tie.red_surj g
  obtain ⟨κ1, hκ1f, hκ1q⟩ := exists_finLift D.sp.X' (q1 : Bridge.Gf D.sp.X')
  have hq : finE D.sp.X' κ1 ∈ lev D.sp.cm D.sp.X'.gram R.βX (flagL (R.datXt t)) := by
    rw [finE_eq, hκ1q]; exact q1.2
  refine ⟨κ1, hκ1f, hq.1, ?_⟩
  rw [finE_eq, hκ1q, ← hred t q1, hq1]
end Formalism.IndefR.Eqv.Act
