-- Prove2me | solution 1 for GlobalTheory.T.principal_series_irreducible_unram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:17.719801+00:00
-- url     : https://prove2.me/submissions/6ddfbf15-d418-4051-9ec1-a536f121bf80

import Mathlib
import Definitions.hex_0a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesIrreducibleUnram
import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_05.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesIrreducibleUnramStatement
import Theorems.hex_48.hex_fa.Thm_P2M_GlobalTheory_PrinTwo_Irr_isIrreducible_prod__7b7c966810dd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (μ₁ μ₂ : kˣ →* ℂˣ), GlobalTheory.SplitWeil.IsUnram μ₁ → GlobalTheory.SplitWeil.IsUnram μ₂ →
    μ₁ ≠ μ₂ * GlobalTheory.SmGL.absPow k 1 → μ₂ ≠ μ₁ * GlobalTheory.SmGL.absPow k 1 →
    (GlobalTheory.SmGL.prod₂ (GlobalTheory.SmGL.detRep (Fin 1) μ₁) (GlobalTheory.SmGL.detRep (Fin 1) μ₂)).IsIrreducible := by
  first | exact @GlobalTheory.PrinTwo.Irr.isIrreducible_prod₂ | exact GlobalTheory.PrinTwo.Irr.isIrreducible_prod₂ | (intros; apply GlobalTheory.PrinTwo.Irr.isIrreducible_prod₂ <;> assumption)
end _root_.GlobalTheory.T
