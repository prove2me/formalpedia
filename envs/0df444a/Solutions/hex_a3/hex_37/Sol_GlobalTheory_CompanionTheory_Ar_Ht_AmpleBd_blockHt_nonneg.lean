-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd.blockHt_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:22:21.157802+00:00
-- url     : https://prove2.me/submissions/c313b5fe-1be4-4161-9f6a-d5a199de8c2d

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_89.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArchimedeanValueBoundStatement
import Definitions.hex_13.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNormStatement
import Definitions.hex_53.hex_25.Def_ReciprocityTheory_SemistableReduction_LogNormCoeffSubLeBlockSphereLogMean
import Definitions.hex_e9.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AmpleHeightBounds
import Theorems.hex_ec.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_log_sup_support
import Theorems.hex_2e.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_log_support
import Theorems.hex_e6.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_product_formula
import Theorems.hex_10.hex_61.Thm_GlobalTheory_CompanionTheory_Ar_Ht_AmpleBd_finsum_le_of_le
import Theorems.hex_d9.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Ht_SecLow_product_formula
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
theorem _root_.solution (w : (Σ k, ι k) → L) (k : K) (h : ∃ i, w ⟨k, i⟩ ≠ 0) : 0 ≤ blockHt L w k := by
  obtain ⟨i₀, hi₀⟩ := h
  refine mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) ?_
  rw [← product_formula hi₀]
  refine add_le_add ?_ (Finset.sum_le_sum fun σ _ => ?_)
  · refine finsum_le_of_le (log_support hi₀) (log_sup_support (fun i => w ⟨k, i⟩) ⟨i₀, hi₀⟩) fun v => ?_
    have hp : 0 < v (w ⟨k, i₀⟩) := by
      have : v (w ⟨k, i₀⟩) ≠ 0 := by simpa using hi₀
      exact lt_of_le_of_ne (apply_nonneg v _) this.symm
    exact Real.log_le_log hp (le_ciSup (f := fun i => v (w ⟨k, i⟩)) (Set.finite_range _).bddAbove i₀)
  · exact Real.log_le_log (norm_pos_iff.2 ((map_ne_zero σ).2 hi₀))
      (norm_le_bnorm (fun p => σ (w p)) k i₀)
end GlobalTheory.CompanionTheory.Ar.Ht.AmpleBd
