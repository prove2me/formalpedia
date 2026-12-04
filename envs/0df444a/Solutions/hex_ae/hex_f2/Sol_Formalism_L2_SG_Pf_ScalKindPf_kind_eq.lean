-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ScalKindPf.kind_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:10:28.09864+00:00
-- url     : https://prove2.me/submissions/32858dcb-c211-4a04-b455-8e091c7c68cd

import Mathlib
import Definitions.hex_b8.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_ExistsNeZeroMem
import Definitions.hex_18.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBAt
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_fd.hex_d9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ScalKindPf
import Theorems.hex_19.hex_88.Thm_Formalism_L2_SG_Pf_ScalKindPf_sgnL_ne
import Theorems.hex_b1.hex_ca.Thm_Formalism_L2_SG_Pf_ScalKindPf_sgnL_succ
import Theorems.hex_8c.hex_7a.Thm_Formalism_L2_SG_Pf_ScalKindPf_dmin_eq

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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalKindPf
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
open Formalism.L2.SG.LsDatumB
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.ScalKindPf
theorem _root_.solution {u u' : D.what₂.Word} {F' : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)} {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)}
    {w : Point D.host.E (D.R.rS + 1)} (hc : IsInCell (ZhatOM (ZhatL (lf D F0) F')) w) :
    kind w = if Dr (lf D F0) F' = 0 then none else some (Dr1 (lf D F0) F' / Dr (lf D F0) F') := by
  have h1 := dmin_eq hc D.R.rS (Nat.le_succ _)
  have h2 := dmin_eq hc (D.R.rS + 1) le_rfl
  unfold kind zetaOf
  rw [h1, h2, sgnL_succ]
  have hs := sgnL_ne (D := D) D.R.rS
  by_cases h0 : leadMinorE (ZhatL (lf D F0) F') D.R.rS = 0
  · have h0' : Dr (lf D F0) F' = 0 := h0
    rw [if_pos (by rw [h0, mul_zero]), if_pos h0']
  · have h0' : Dr (lf D F0) F' ≠ 0 := h0
    rw [if_neg (mul_ne_zero hs h0), if_neg h0', mul_div_mul_left _ _ hs]
    rfl
end Formalism.L2.SG.Pf.ScalKindPf
