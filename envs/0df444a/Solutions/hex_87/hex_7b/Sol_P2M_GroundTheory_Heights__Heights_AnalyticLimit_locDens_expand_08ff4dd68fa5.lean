-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_locDens_expand_08ff4dd68fa5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:18:59.533733+00:00
-- url     : https://prove2.me/submissions/923da8f7-4137-4f88-93cf-c46d0dd93c23

import Mathlib
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_31.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPolynomialInWeights
import Theorems.hex_9a.hex_31.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_hessC_finset_sum_8ccaf9ba300e
import Theorems.hex_3c.hex_ac.Thm_ReciprocityTheory_AnForm_A_exists_multilinearMap_eq_mdisc
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_90.hex_8e.Thm_ReciprocityTheory_AnForm_M_potential_contDiffAt
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm (hessC maDens mdisc)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt ChartPartition locDens integralWith
  MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution (A : FinHolAtlas D X) (Φ : Fin D → LocPot X) (B : Fin D → ι → LocPot X)
    (hB : ∀ k o, IsPotential A (B k o)) (x : ι → ℝ)
    (hΦ : ∀ k b z, (Φ k).φ b z = ∑ o, x o * (B k o).φ b z) (j : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ (A.chart j).target) :
    locDens A Φ j y = ∑ σ : Fin D → ι, (∏ k, x (σ k)) * locDens A (fun k => B k (σ k)) j y := by
  let f : Fin D → ι → (Fin D → ℂ) → ℝ := fun k o y' =>
    (B k o).φ ((A.chart j).symm y) ((A.chart j).symm y')
  have hS : ∀ k, hessC (fun y' => (Φ k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y =
      ∑ o, (x o : ℂ) • hessC (f k o) y := fun k => by
    simp_rw [hΦ]
    exact hessC_finset_sum _ _ (f k) y fun o _ =>
      ReciprocityTheory.AnForm.M.potential_contDiffAt A (B k o) (hB k o) j hy
  obtain ⟨M, hM⟩ := ReciprocityTheory.AnForm.A.exists_multilinearMap_eq_mdisc (D := D)
  have hL : locDens A Φ j y =
      (D.factorial : ℝ) * (2 / Real.pi) ^ D * (M fun k => ∑ o, (x o : ℂ) • hessC (f k o) y).re := by
    simp only [locDens, maDens, hS, hM]
  have hR : ∀ σ : Fin D → ι, locDens A (fun k => B k (σ k)) j y =
      (D.factorial : ℝ) * (2 / Real.pi) ^ D * (M fun k => hessC (f k (σ k)) y).re := fun σ => by
    rw [hM]
    rfl
  rw [hL, MultilinearMap.map_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [MultilinearMap.map_smul_univ, hR, smul_eq_mul, ← Complex.ofReal_prod, Complex.re_ofReal_mul]
  ring
end GroundTheory.Heights₂.Heights.AnalyticLimit
