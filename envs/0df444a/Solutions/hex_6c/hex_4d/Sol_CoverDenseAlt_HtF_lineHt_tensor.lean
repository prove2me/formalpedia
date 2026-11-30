-- Prove2me | solution 1 for CoverDenseAlt.HtF.lineHt_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:51:20.660536+00:00
-- url     : https://prove2.me/submissions/bbb0f43d-decd-44ce-b69c-369e8a08bdd2

import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
import Definitions.hex_5c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsVerticalBound
import Definitions.hex_a8.hex_2a.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_PtsIntegralMap
import Definitions.hex_14.hex_81.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_IntersectionNumberEqLineHeight
import Theorems.hex_5a.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_support_finite
import Theorems.hex_cb.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_IsGrNorm_pos
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
noncomputable section
open CoverDenseAlt CoverDenseAlt.HtF
open CoverDenseAlt.Rename₂
open GroundTheory.Heights₂.Heights (blockIdx flatCone unflatCone Cone BlockNonzero orbitIdeal coordField coordVec height
  blockNonzero_unflatCone_iff chartMonomial)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace CoverDenseAlt.HtF
theorem _root_.solution (A B : HermLine ι) (L : Type) [Field L] [NumberField L] (w : (Σ k, ι k) → L)
    (hw : ∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) : lineHt (A.tensor B) L w = lineHt A L w + lineHt B L w := by
  have hA := SecLow.support_finite w hw fun k => (A.a k : ℝ)
  have hB := SecLow.support_finite w hw fun k => (B.a k : ℝ)
  have hfin : (∑ᶠ v : FinitePlace L, ∑ k, ((A.tensor B).a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩))) =
      (∑ᶠ v : FinitePlace L, ∑ k, (A.a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩))) +
      ∑ᶠ v : FinitePlace L, ∑ k, (B.a k : ℝ) * Real.log (⨆ i, v (w ⟨k, i⟩)) := by
    rw [← finsum_add_distrib hA hB]
    refine finsum_congr fun v => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [HermLine.tensor, Pi.add_apply, Int.cast_add]
    ring
  have hinf : (∑ σ : L →+* ℂ, Real.log ((A.tensor B).h fun p => σ (w p))) =
      (∑ σ : L →+* ℂ, Real.log (A.h fun p => σ (w p))) + ∑ σ : L →+* ℂ, Real.log (B.h fun p => σ (w p)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hz : ∀ k, ∃ i, (fun p => σ (w p)) ⟨k, i⟩ ≠ 0 := fun k =>
      let ⟨i, hi⟩ := hw k; ⟨i, (map_ne_zero σ).2 hi⟩
    exact Real.log_mul (A.pos _ hz).ne' (B.pos _ hz).ne'
  unfold lineHt ptHt
  beta_reduce
  rw [hfin, hinf]
  ring
end CoverDenseAlt.HtF
