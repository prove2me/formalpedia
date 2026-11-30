-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData_adjoin___div_eq_adjoin_inv_2d29cf49ac92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:39.630288+00:00
-- url     : https://prove2.me/submissions/39002d00-0fd2-4553-b9b8-3f278c7fbc11

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_c0.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartPowNeZero
import Definitions.hex_87.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ChartRingDescriptionAltHolds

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
    Algebra.adjoin ℤ ((chartRing P c : Set (FunField P)) ∪ Set.range fun i ↦ D.ξ c i / D.ξ c j) =
      Algebra.adjoin ℤ ((chartRing P c : Set (FunField P)) ∪ {(D.ξ c j)⁻¹}) := by
  set S := Algebra.adjoin ℤ ((chartRing P c : Set (FunField P)) ∪ {(D.ξ c j)⁻¹})
  set T := Algebra.adjoin ℤ ((chartRing P c : Set (FunField P)) ∪
    Set.range fun i ↦ D.ξ c i / D.ξ c j)
  have hAS : (chartRing P c : Set (FunField P)) ⊆ S := fun x hx ↦ Algebra.subset_adjoin (Or.inl hx)
  have hAT : (chartRing P c : Set (FunField P)) ⊆ T := fun x hx ↦ Algebra.subset_adjoin (Or.inl hx)
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, rfl⟩)
    · exact hAS hx
    · show D.ξ c i / D.ξ c j ∈ S
      rw [div_eq_mul_inv]
      exact S.mul_mem (hAS (D.chart c hc i)) (Algebra.subset_adjoin (Or.inr rfl))
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | hx)
    · exact hAT hx
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      obtain ⟨u, hu, hsum⟩ := D.unit c hc
      have h : (D.ξ c j)⁻¹ = ∑ i, u i * (D.ξ c i / D.ξ c j) := by
        rw [← one_mul (D.ξ c j)⁻¹, ← hsum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [ξ]
        ring
      rw [h]
      exact T.sum_mem fun i _ ↦ T.mul_mem (hAT (hu i)) (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
