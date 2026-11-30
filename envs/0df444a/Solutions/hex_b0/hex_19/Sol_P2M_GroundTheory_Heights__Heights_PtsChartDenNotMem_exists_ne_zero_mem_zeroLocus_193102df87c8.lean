-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_PtsChartDenNotMem_exists_ne_zero_mem_zeroLocus_193102df87c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:09:50.20911+00:00
-- url     : https://prove2.me/submissions/1f6dd38e-8957-4de5-9582-f367c8d437cc

import Mathlib
import Definitions.hex_3c.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDenNotMem
import Definitions.hex_1d.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsChartDim
import Definitions.hex_56.hex_09.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChartA
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_bd.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsChartDenNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial Algebra ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.PtsChartDenNotMem
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.PtsChartDenNotMem
theorem _root_.solution {σ : Type} [Fintype σ] (W : Ideal (MvPolynomial σ ℂ)) [W.IsPrime]
    (hW : (1 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ ℂ ⧸ W)) :
    ∃ w ∈ zeroLocus ℂ W, w ≠ 0 := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  have hv : vanishingIdeal ℂ (zeroLocus ℂ W) = W.radical := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) W
  have hX : ∀ a, (X a : MvPolynomial σ ℂ) ∈ W := by
    intro a
    rw [← Ideal.IsPrime.radical (inferInstance : W.IsPrime), ← hv, mem_vanishingIdeal_iff]
    intro x hx
    rw [h x hx, aeval_X, Pi.zero_apply]
  have hsurj : Function.Surjective (algebraMap ℂ (MvPolynomial σ ℂ ⧸ W)) := by
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨c, rfl⟩
    | add f g hf hg =>
      obtain ⟨c1, hc1⟩ := hf
      obtain ⟨c2, hc2⟩ := hg
      exact ⟨c1 + c2, by rw [map_add, hc1, hc2, map_add]⟩
    | mul_X f a _ =>
      exact ⟨0, by rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.2 (hX a), mul_zero, map_zero]⟩
  have hle := ringKrullDim_le_of_surjective _ hsurj
  rw [ringKrullDim_eq_zero_of_field] at hle
  have := hW.trans hle
  exact absurd this (by decide)
end GroundTheory.Heights₂.Heights.PtsChartDenNotMem
