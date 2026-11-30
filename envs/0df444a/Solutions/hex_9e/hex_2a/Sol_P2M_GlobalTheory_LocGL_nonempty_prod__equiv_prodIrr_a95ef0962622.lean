-- Prove2me | solution 1 for P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_a95ef0962622
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:46:24.677318+00:00
-- url     : https://prove2.me/submissions/3b1acf9f-8a68-48b1-b7f0-94ce60e21112

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Theorems.hex_07.hex_cb.Thm_P2M_GlobalTheory_LocGL_nonempty_prod__equiv_prodIrr_pair_7881e808f7b3
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}
namespace GlobalTheory.LocGL
theorem _root_.solution {r t : ℕ} (π₁ : Representation ℂ (GL (Fin r) k) V) (s₁ : IsSmooth π₁)
    (i₁ : π₁.IsIrreducible) (π₂ : Representation ℂ (GL (Fin t) k) W) (s₂ : IsSmooth π₂) (i₂ : π₂.IsIrreducible)
    (hd : ∑ a, (![IrrGL.of π₁ s₁ i₁, IrrGL.of π₂ s₂ i₂] a).1 = r + t) :
    Nonempty ((prod₂ π₁ π₂).Equiv (prodIrr ![IrrGL.of π₁ s₁ i₁, IrrGL.of π₂ s₂ i₂] hd)) := by
  obtain ⟨E⟩ := nonempty_prod₂_equiv_prodIrr_pair (IrrGL.of π₁ s₁ i₁) (IrrGL.of π₂ s₂ i₂) hd
  exact ⟨(prod₂Equiv (IrrGL.equivOf π₁ s₁ i₁) (IrrGL.equivOf π₂ s₂ i₂)).trans E⟩
end GlobalTheory.LocGL
