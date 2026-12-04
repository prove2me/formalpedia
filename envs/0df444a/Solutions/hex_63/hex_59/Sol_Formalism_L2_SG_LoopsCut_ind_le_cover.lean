-- Prove2me | solution 1 for Formalism.L2.SG.LoopsCut.ind_le_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:00:21.224198+00:00
-- url     : https://prove2.me/submissions/6852aae2-600a-4947-a017-f7bf94ff5fb7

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
variable {τ Rw I H H₁ : Type} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] (X : PB.Terms τ Rw I H H₁)
namespace Formalism.L2.SG.LoopsCut
theorem _root_.solution {f : τ × τ → ℝ} (hf : ∀ p, 0 ≤ f p) (S : Finset ℕ) (P : ℕ → Set (τ × τ))
    (P' Q : Set (τ × τ)) (hQ : Q ⊆ (⋃ s ∈ S, P s) ∪ P') (p : τ × τ) :
    Q.indicator f p ≤ ∑ s ∈ S, (P s).indicator f p + P'.indicator f p := by
  have hnn : ∀ (R : Set (τ × τ)), 0 ≤ R.indicator f p := fun R => Set.indicator_nonneg (fun q _ => hf q) p
  have hsum : 0 ≤ ∑ s ∈ S, (P s).indicator f p := Finset.sum_nonneg (fun i _ => hnn (P i))
  by_cases hp : p ∈ Q
  · rw [Set.indicator_of_mem hp]
    rcases (Set.mem_union _ _ _).1 (hQ hp) with h | h
    · obtain ⟨s, hsS, hps⟩ := Set.mem_iUnion₂.1 h
      have h1 : (P s).indicator f p = f p := Set.indicator_of_mem hps f
      have h2 : (P s).indicator f p ≤ ∑ s ∈ S, (P s).indicator f p :=
        Finset.single_le_sum (f := fun s => (P s).indicator f p) (fun i _ => hnn (P i)) hsS
      have h3 := hnn P'
      linarith
    · have h1 : P'.indicator f p = f p := Set.indicator_of_mem h f
      linarith
  · rw [Set.indicator_apply, if_neg hp]
    exact add_nonneg hsum (hnn P')
end Formalism.L2.SG.LoopsCut
