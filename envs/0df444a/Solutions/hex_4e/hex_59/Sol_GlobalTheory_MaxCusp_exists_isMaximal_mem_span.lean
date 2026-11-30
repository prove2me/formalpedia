-- Prove2me | solution 1 for GlobalTheory.MaxCusp.exists_isMaximal_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:26:12.312628+00:00
-- url     : https://prove2.me/submissions/4a1a7416-e428-42e2-89b2-f54d1922ff01

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
import Theorems.hex_37.hex_03.Thm_GlobalTheory_MaxCusp_isIsotropicSub_span
import Theorems.hex_62.hex_f1.Thm_GlobalTheory_MaxCusp_exists_isMaximal_ge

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
namespace GlobalTheory.MaxCusp
theorem _root_.solution (X : Data E r) {ξ : Fin r → E} (hξ : herm X.Gm ξ ξ = 0) :
    ∃ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X u ∧ ξ ∈ Submodule.span E (Set.range u) := by
  obtain ⟨d, u, hu, h⟩ := exists_isMaximal_ge X (V := Submodule.span E {ξ})
    (isIsotropicSub_span (by rintro _ rfl _ rfl; exact hξ))
  exact ⟨d, u, hu, h (Submodule.mem_span_singleton_self ξ)⟩
end GlobalTheory.MaxCusp
