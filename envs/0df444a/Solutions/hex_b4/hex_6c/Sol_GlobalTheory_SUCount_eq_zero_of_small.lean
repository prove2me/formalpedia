-- Prove2me | solution 1 for GlobalTheory.SUCount.eq_zero_of_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:44:13.913414+00:00
-- url     : https://prove2.me/submissions/d58959f6-a410-4094-9c19-a44a575728e3

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_2a.hex_82.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__NotIsSRepsEmpty_62b898542024610c
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
import Definitions.hex_a7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualLatticeRealCompletion
import Definitions.hex_e4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCongruenceIffCompletion
import Definitions.hex_85.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInvertibleUnitaryAdelicMatrixOfRationalUnitary
import Definitions.hex_64.hex_02.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsFundamentalDomainAndQuotMeasureEq
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.SUCount
open GlobalTheory.UCls.Model GlobalTheory.SUVol.TamModel
open scoped Pointwise nonZeroDivisors TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.SUCount
theorem _root_.solution {Ψ : Finset (E →+* ℂ)}
    (hΨ : ∀ τ : E →+* ℂ, τ ∈ Ψ ↔ ComplexEmbedding.conjugate τ ∉ Ψ) (α : 𝓞 E)
    (h : ∀ τ ∈ Ψ, ‖τ (α : E)‖ < 1) : α = 0 := by
  by_contra h0
  obtain ⟨σ, hσ⟩ := exists_conjugate_one_le_norm h0
  by_cases hs : σ ∈ Ψ
  · exact absurd (h σ hs) (not_lt.2 hσ)
  · have h1 : ComplexEmbedding.conjugate σ ∈ Ψ := by
      by_contra h2; exact hs ((hΨ σ).2 h2)
    have h2 := h _ h1
    rw [ComplexEmbedding.conjugate_coe_eq, Complex.norm_conj] at h2
    exact absurd h2 (not_lt.2 hσ)
end GlobalTheory.SUCount
