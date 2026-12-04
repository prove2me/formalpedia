-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.log_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:32.233706+00:00
-- url     : https://prove2.me/submissions/f59dc14a-c62e-4897-a4b7-60970b9ff8d3

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Cnt Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
  Formalism.FourierDecayAlt
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LoopsCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution {k f lk Cl L A₀ ρ : ℝ} (hk1 : 1 ≤ k) (hL : 1 ≤ L) (hCl0 : 0 < Cl) (hfl : Cl * L ≤ f * lk)
    (hClA : 3 + 6 * Real.log (3 * A₀) ≤ Cl) (hA : 1 ≤ A₀) (hρ1 : 1 ≤ ρ) (hlogρ : Real.log ρ ≤ k / 8) :
    6 * Real.log (3 * (A₀ * ρ ^ 3)) ≤ k * f * lk := by
  have hA3 : 0 < 3 * A₀ := by linarith
  have hρpos : 0 < ρ := by linarith
  have hlog : Real.log (3 * (A₀ * ρ ^ 3)) = Real.log (3 * A₀) + 3 * Real.log ρ := by
    rw [← mul_assoc, Real.log_mul hA3.ne' (pow_pos hρpos 3).ne', Real.log_pow]
    push_cast
    ring
  have hlA : 0 ≤ Real.log (3 * A₀) := Real.log_nonneg (by linarith)
  have hfl2 : Cl ≤ f * lk := le_trans (le_mul_of_one_le_right hCl0.le hL) hfl
  have h3 : 3 + 6 * Real.log (3 * A₀) ≤ f * lk := le_trans hClA hfl2
  have h4 : k * (3 + 6 * Real.log (3 * A₀)) ≤ k * (f * lk) := mul_le_mul_of_nonneg_left h3 (by linarith)
  rw [hlog]
  nlinarith [mul_nonneg (sub_nonneg.2 hk1) hlA, h4, hlogρ]
end Formalism.L2.SG.LoopsCut
