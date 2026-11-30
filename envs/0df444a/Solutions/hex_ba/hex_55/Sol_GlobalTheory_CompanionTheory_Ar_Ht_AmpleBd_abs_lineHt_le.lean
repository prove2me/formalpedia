-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.abs_lineHt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:53.546451+00:00
-- url     : https://prove2.me/submissions/7ab12065-d080-4553-90f7-99bc7b861146

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_e9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBounds
import Theorems.hex_59.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_avg_abs_le
import Theorems.hex_1e.hex_2b.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_exists_bound
import Theorems.hex_a3.hex_37.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_blockHt_nonneg
import Theorems.hex_7b.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_ptHt_eq
import Theorems.hex_d3.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_ArchBd_exists_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
theorem _root_.solution (B : HermLine ι) (hB : IsSmoothHerm B) :
    ∃ n C : ℝ, 0 ≤ n ∧ 0 ≤ C ∧ ∀ (L : Type) [Field L] [NumberField L] (w : (Σ k, ι k) → L),
      (∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) → |lineHt B L w| ≤ n * sumHt L w + C := by
  obtain ⟨C, hC0, hC⟩ := exists_bound B hB
  refine ⟨∑ k, |(B.a k : ℝ)|, C, Finset.sum_nonneg fun _ _ => abs_nonneg _, hC0, fun L _ _ w hw => ?_⟩
  have hh : ∀ k, 0 ≤ blockHt L w k := fun k => blockHt_nonneg w k (hw k)
  unfold lineHt
  rw [ptHt_eq _ _ w hw]
  refine (abs_add_le _ _).trans (add_le_add ?_ (avg_abs_le _ fun σ => hC _ fun k => ?_))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    unfold sumHt
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul, abs_of_nonneg (hh k)]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun k => |(B.a k : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k)) (hh k)
  · obtain ⟨i, hi⟩ := hw k
    exact ⟨i, (map_ne_zero σ).2 hi⟩
end GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
