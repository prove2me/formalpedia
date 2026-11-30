-- Prove2me | solution 1 for GlobalTheory.MaxCusp.exists_form_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T02:48:26.664227+00:00
-- url     : https://prove2.me/submissions/116d445f-7962-4075-a45a-5791ec1e769f

import Mathlib
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
import Definitions.hex_b2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsHermOfMemLZ
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Theorems.hex_da.hex_a5.Thm_GlobalTheory_MaxCusp_form_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ} (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution (φ : hermSub X.Ψ d →ₗ[ℝ] ℝ) : ∃ χ, IsHerm χ ∧ form X χ = φ := by
  obtain ⟨χ, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := hermSub X.Ψ d)).symm).1 (form_injective X) φ
  exact ⟨χ.1, χ.2, h⟩
end GlobalTheory.MaxCusp
