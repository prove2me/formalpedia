-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.ampSum_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:07:37.413152+00:00
-- url     : https://prove2.me/submissions/bd3b7f25-cb1d-41fd-a98e-ab0f5da355a0

import Mathlib
import Definitions.hex_63.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RowsConc
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_5d.hex_70.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_MinkowskiDividesFactorialOfBound
import Definitions.hex_37.hex_d7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyGenusBoundOfSiegelRatio
import Definitions.hex_52.hex_2c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LoopsCut
import Theorems.hex_63.hex_59.Thm_Formalism_L2_SG_LoopsCut_ind_le_cover
import Theorems.hex_fe.hex_ac.Thm_Formalism_L2_SG_LoopsCut_amp_summable
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add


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
theorem _root_.solution (hv : Summable (fun t => ‖X.vec t‖)) (S : Finset ℕ) (P : ℕ → Set (τ × τ))
    (P' Q : Set (τ × τ)) (hQ : Q ⊆ (⋃ s ∈ S, P s) ∪ P') :
    RowsOther.ampSum X Q ≤ ∑ s ∈ S, RowsOther.ampSum X (P s) + RowsOther.ampSum X P' := by
  have hs : ∀ R : Set (τ × τ), Summable (R.indicator (fun p : τ × τ => ‖X.vec p.1‖ * ‖X.vec p.2‖)) :=
    fun R => amp_summable X hv R
  have hsum : Summable (fun p => ∑ s ∈ S, (P s).indicator (fun p : τ × τ => ‖X.vec p.1‖ * ‖X.vec p.2‖) p +
      P'.indicator (fun p : τ × τ => ‖X.vec p.1‖ * ‖X.vec p.2‖) p) :=
    (summable_sum fun s _ => hs (P s)).add (hs P')
  have hle := Summable.tsum_le_tsum
    (fun p => ind_le_cover (fun p => mul_nonneg (norm_nonneg (X.vec p.1)) (norm_nonneg (X.vec p.2))) S P P' Q hQ p)
    (hs Q) hsum
  unfold RowsOther.ampSum
  rw [Summable.tsum_add (summable_sum fun s _ => hs (P s)) (hs P'),
    Summable.tsum_finsetSum (fun s _ => hs (P s))] at hle
  exact hle
end Formalism.L2.SG.LoopsCut
