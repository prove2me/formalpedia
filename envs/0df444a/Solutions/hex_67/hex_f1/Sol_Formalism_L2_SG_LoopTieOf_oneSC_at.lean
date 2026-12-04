-- Prove2me | solution 1 for Formalism.L2.SG.LoopTieOf.oneSC_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:43:50.274179+00:00
-- url     : https://prove2.me/submissions/d1b2f0fc-153f-474f-b756-1fe39ee8064c

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Definitions.hex_d1.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTieOf
import Theorems.hex_d0.hex_3e.Thm_Formalism_L2_SG_LoopTieOf_classOne_le
import Theorems.hex_b9.hex_88.Thm_Formalism_L2_SG_LoopTieOf_gam_mul_le
import Theorems.hex_6d.hex_83.Thm_Formalism_L2_SG_LoopTieOf_ddC_eq
import Theorems.hex_3c.hex_b1.Thm_Formalism_L2_SG_LoopTieOf_oneB_eq
import Theorems.hex_d4.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_gaG_nonneg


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.Full Formalism.L2.SG.PackageTie2
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopTieOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} {Y : Full X} {hF : FinX Y} {hI : SIso D.s (sOf hF)}
namespace Formalism.L2.SG.LoopTieOf
theorem _root_.solution (T : TermTie D) (hJ : JtPin hF hI T) (hW : WRowPin hF hI T) (hC : FibreCount Y) (hG : GamPin Y)
    {large₂ : SizeData₂ D} {u u' : D.what₂.Word} {C1 : ℝ} (L : LoopTie D large₂ T u u' C1) (hFo : UnitaryVolumeMass.FormAt D u)
    (hCT : Formalism.L2.SG.RowsConc.ConcTie X Y) (C0 C : ℝ) (hC0' : 0 ≤ C)
    (h1 : Formalism.MainNotions.BridgeLemma.RowsOne T L C) :
    LoopsCut.ClassLe (Y.tO u u') ((Y.tO u u').nsc (Y.tO u u').genSet)
      (max 1 C0 * LoopsCut.oneT C D.R.k D.R.rS D.R.f large₂.sc.b (X.B.g : ℝ) (GamS D large₂) *
        Formalism.L2.SG.RowsConc.ddC X Y u u') := by
  unfold LoopsCut.ClassLe
  rw [← oneB_eq (X := X) C, ddC_eq hCT]
  have hcl := gam_mul_le hG L hFo (classOne_le T hJ hW hC L C h1)
  have hA : 0 ≤ Formalism.L2.SG.RowsOther.ampSum (Y.tO u u') ((Y.tO u u').nsc (Y.tO u u').genSet) := by
    unfold Formalism.L2.SG.RowsOther.ampSum
    exact tsum_nonneg fun p => Set.indicator_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) p
  have hg0 : 0 ≤ (Y.tO u u').Gam1 := by
    rw [hG u u']
    exact Formalism.MainNotions.BridgeLemma.gaG_nonneg D
  have hq : 0 ≤ (D.duS u : ℝ) * (Formalism.MainNotions.BridgeLemma.oneB D large₂ C * Formalism.MainNotions.BridgeLemma.rDD D u') :=
    le_trans (mul_nonneg hg0 hA) hcl
  have hM1 : 1 ≤ max 1 C0 := le_max_left _ _
  calc _ ≤ _ := hcl
    _ ≤ max 1 C0 * ((D.duS u : ℝ) * (Formalism.MainNotions.BridgeLemma.oneB D large₂ C * Formalism.MainNotions.BridgeLemma.rDD D u')) :=
      le_mul_of_one_le_left hq hM1
    _ = _ := by ring
end Formalism.L2.SG.LoopTieOf
