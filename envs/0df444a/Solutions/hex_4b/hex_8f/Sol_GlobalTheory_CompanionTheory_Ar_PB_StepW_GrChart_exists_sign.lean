-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart.exists_sign
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:16:32.803979+00:00
-- url     : https://prove2.me/submissions/4e67589e-e151-4142-9a56-2bf94d3e3a88

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_60.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsPermOfRange
import Theorems.hex_18.hex_fa.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_GrChart_exists_perm_of_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
variable {N m : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
theorem _root_.solution (S : Finset (Fin N)) (φ : Fin S.card → Fin N) (hφ : Function.Injective φ) :
    ∃ ε : ℂ, ∀ h : Matrix (Fin N) (Fin N) ℂ,
      (h.submatrix φ (S.orderEmbOfFin rfl)).det = ε * minorIJ h (Finset.univ.image φ) S := by
  have hT : (Finset.univ.image φ).card = S.card := by
    rw [Finset.card_image_of_injective _ hφ, Finset.card_univ, Fintype.card_fin]
  obtain ⟨σ, hσ⟩ := exists_perm_of_range φ ((Finset.univ.image φ).orderEmbOfFin hT) hφ (by
    rw [Finset.range_orderEmbOfFin]
    rintro _ ⟨i, rfl⟩
    simp)
  refine ⟨((Equiv.Perm.sign σ : ℤ) : ℂ), fun h => ?_⟩
  rw [minorIJ, dif_pos hT]
  have key : h.submatrix φ (S.orderEmbOfFin rfl) =
      (h.submatrix ((Finset.univ.image φ).orderEmbOfFin hT) (S.orderEmbOfFin rfl)).submatrix σ id := by
    ext x t
    simp only [Matrix.submatrix_apply, id]
    rw [congrFun hσ x]
    rfl
  rw [key, Matrix.det_permute]
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GrChart
