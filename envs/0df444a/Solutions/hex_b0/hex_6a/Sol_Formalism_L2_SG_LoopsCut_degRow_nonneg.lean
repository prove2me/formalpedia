-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.degRow_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:25:58.12269+00:00
-- url     : https://prove2.me/submissions/62a42f03-e49d-4cc6-85a5-3f6538162557

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {C : ℝ} {k m f s : ℕ} {b g v Gam : ℝ} {Xi : ℕ → ℝ} (hC : 0 ≤ C) (hb : 0 < b) (hg : 0 < g)
    (hv : 0 ≤ v) (hG : 0 ≤ Gam) (hX : 0 ≤ Xi s) : 0 ≤ Formalism.HermitianLatticeCounting.LatticeSumBounds.degRow C k m f s b g v Gam Xi := by
  unfold Formalism.HermitianLatticeCounting.LatticeSumBounds.degRow
  have hH : 0 ≤ Formalism.HermitianLatticeCounting.LatticeSumBounds.bigH C m f b := by
    unfold Formalism.HermitianLatticeCounting.LatticeSumBounds.bigH
    exact Real.rpow_nonneg hb.le _
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) hX) ?_)
    (Real.rpow_nonneg hH _)) ?_) hG) (Real.exp_pos _).le) ?_
  · exact pow_nonneg (div_nonneg (by norm_num) hg.le) _
  · exact pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hv) _
  · exact pow_nonneg hC _
  · exact pow_nonneg (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) _
  · exact pow_nonneg (div_nonneg hC (Nat.cast_nonneg _)) _
end Formalism.L2.SG.LoopsCut
