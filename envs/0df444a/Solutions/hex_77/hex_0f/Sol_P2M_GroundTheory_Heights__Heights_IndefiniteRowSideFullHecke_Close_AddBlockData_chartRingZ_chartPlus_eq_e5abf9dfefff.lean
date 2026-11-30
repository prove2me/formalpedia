-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData_chartRingZ_chartPlus_eq_e5abf9dfefff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:06:47.608393+00:00
-- url     : https://prove2.me/submissions/33564b77-c7f5-450e-8a5c-e425819829cb

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_c0.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartPowNeZero
import Definitions.hex_87.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds
import Theorems.hex_42.hex_08.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData___div___eq_df1a8a689b0d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
variable {P : ArithVariety n} (D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
theorem _root_.solution {c : (k : ι) → Fin (n k + 1)} (hc : IsLive P c)
    (j : Fin (D.m + 1)) :
    chartRingZ D.yPlus (D.chartPlus c j) =
      Algebra.adjoin ℤ ((chartRing P c : Set (FunField P)) ∪
        Set.range fun i ↦ D.ξ c i / D.ξ c j) := by
  have hrange : (Set.range fun p : Coord D.dims ↦ D.yPlus p / D.yPlus ⟨p.1, D.chartPlus c j p.1⟩) =
      (Set.range fun v : Coord n ↦ genPt P v / genPt P ⟨v.1, c v.1⟩) ∪
        Set.range fun i ↦ D.ξ c i / D.ξ c j := by
    ext x
    constructor
    · rintro ⟨⟨_ | k, i⟩, rfl⟩
      · exact Or.inr ⟨i, D.ξ_div_ξ_eq hc i j⟩
      · exact Or.inl ⟨⟨k, i⟩, rfl⟩
    · rintro (⟨v, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨⟨some v.1, v.2⟩, rfl⟩
      · exact ⟨⟨none, i⟩, (D.ξ_div_ξ_eq hc i j).symm⟩
  rw [chartRingZ, hrange]
  apply le_antisymm
  · refine Algebra.adjoin_mono (Set.union_subset_union_left _ fun x hx ↦ ?_)
    exact Algebra.subset_adjoin hx
  · rw [Algebra.adjoin_le_iff]
    refine Set.union_subset (fun x hx ↦ ?_) fun x hx ↦ Algebra.subset_adjoin (Or.inr hx)
    exact Algebra.adjoin_mono Set.subset_union_left hx
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
