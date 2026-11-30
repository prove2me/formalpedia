-- Prove2me | solution 1 for GlobalTheory.MaxCusp.form_comp_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:50:13.766276+00:00
-- url     : https://prove2.me/submissions/5c3cc361-ff8f-4044-b9db-7c518a77b4e9

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_74.hex_1a.Thm_GlobalTheory_MaxCusp_nuForm_injective
import Theorems.hex_fd.hex_95.Thm_GlobalTheory_MaxCusp_form_comp_lineMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}
variable (X : Data E r)
namespace GlobalTheory.MaxCusp
theorem _root_.solution (χ : X.Ψ → Fin d → Fin d → ℂ) (a : X.Ψ → Fin d → ℂ) (ν : X.Ψ → ℝ) :
    form X χ ∘ₗ lineMap X a = nuForm X ν ↔ ∀ τ, (chiAt X χ a τ).re = ν τ := by
  rw [form_comp_lineMap, (nuForm_injective X).eq_iff, funext_iff]
end GlobalTheory.MaxCusp
