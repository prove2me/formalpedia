-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.scale_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:29:45.286675+00:00
-- url     : https://prove2.me/submissions/653b8301-7343-4513-b326-ad35e0239dff

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut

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
theorem _root_.solution {A₁ A₀ ρ R R' dd : ℝ} (h1 : 1 ≤ A₁) (hA : A₁ ≤ A₀) (hdd : 0 ≤ dd) (hR : R' ≤ ρ ^ 3 * R)
    (hR0 : 0 ≤ R) (hρ : 0 ≤ ρ) : A₁ * R' * dd ≤ A₀ * ρ ^ 3 * R * dd := by
  have hρ3 : 0 ≤ ρ ^ 3 * R := mul_nonneg (pow_nonneg hρ 3) hR0
  have h2 : A₁ * R' ≤ A₀ * (ρ ^ 3 * R) :=
    le_trans (mul_le_mul_of_nonneg_left hR (by linarith)) (mul_le_mul_of_nonneg_right hA hρ3)
  calc A₁ * R' * dd ≤ A₀ * (ρ ^ 3 * R) * dd := mul_le_mul_of_nonneg_right h2 hdd
    _ = A₀ * ρ ^ 3 * R * dd := by ring
end Formalism.L2.SG.LoopsCut
