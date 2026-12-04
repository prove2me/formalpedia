-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.loopsAmp_of_classes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:17:28.321163+00:00
-- url     : https://prove2.me/submissions/15b26653-defb-4ec7-8f7e-d57c6d5b2450

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_fe.hex_ac.Thm_Formalism_L2_SG_LoopsCut_amp_summable
import Theorems.hex_a9.hex_10.Thm_Formalism_L2_SG_LoopsCut_ampSum_cover
import Theorems.hex_36.hex_1d.Thm_Formalism_L2_SG_LoopsCut_pp_cover
import Theorems.hex_be.hex_20.Thm_Formalism_HermitianLatticeCounting_Final_LatticeSumBounds_degRow
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc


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
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution (A C : ℝ) (k r f : ℕ) (b g v Gam : ℝ) (Xi : ℕ → ℝ) (dd : ℝ)
    (hG : 0 ≤ X.Gam1) (hv : Summable (fun t => ‖X.vec t‖)) (hk : ∀ t t', X.s0 t t' ≤ k)
    (hS : ∀ s, 2 ≤ s → s ≤ k → ClassLe X (bigS X s) (A * rowS C k r f s b g v Gam Xi * dd))
    (h1 : ClassLe X (X.nsc X.genSet) (A * oneT C k r f b g Gam * dd)) :
    RowsOther.LoopsAmp X A C k r f b g v Gam Xi dd := by
  refine ⟨amp_summable X hv _, ?_⟩
  have hc := ampSum_cover X hv (Finset.Icc 2 k) (bigS X) (X.nsc X.genSet) (RowsOther.PP X) (pp_cover X k hk)
  have hsum : ∑ s ∈ Finset.Icc 2 k, X.Gam1 * RowsOther.ampSum X (bigS X s) ≤
      ∑ s ∈ Finset.Icc 2 k, A * rowS C k r f s b g v Gam Xi * dd :=
    Finset.sum_le_sum fun s hs => hS s (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2
  have e : ∑ s ∈ Finset.Icc 2 k, A * rowS C k r f s b g v Gam Xi * dd =
      A * (∑ s ∈ Finset.Icc 2 k, Formalism.HermitianLatticeCounting.LatticeSumBounds.ndRow C k (2 * r + 2) f s b g v Gam Xi +
        Gam ^ 2 * ∑ s ∈ Finset.Icc 2 k, Formalism.HermitianLatticeCounting.LatticeSumBounds.degRow C k (2 * r + 2) f s b g v Gam Xi) * dd := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold rowS; ring
  calc X.Gam1 * RowsOther.ampSum X (RowsOther.PP X)
      ≤ X.Gam1 * (∑ s ∈ Finset.Icc 2 k, RowsOther.ampSum X (bigS X s) + RowsOther.ampSum X (X.nsc X.genSet)) :=
        mul_le_mul_of_nonneg_left hc hG
    _ = ∑ s ∈ Finset.Icc 2 k, X.Gam1 * RowsOther.ampSum X (bigS X s) +
          X.Gam1 * RowsOther.ampSum X (X.nsc X.genSet) := by rw [mul_add, Finset.mul_sum]
    _ ≤ ∑ s ∈ Finset.Icc 2 k, A * rowS C k r f s b g v Gam Xi * dd + A * oneT C k r f b g Gam * dd :=
        add_le_add hsum h1
    _ = _ := by rw [e]; unfold oneT; ring
end Formalism.L2.SG.LoopsCut
