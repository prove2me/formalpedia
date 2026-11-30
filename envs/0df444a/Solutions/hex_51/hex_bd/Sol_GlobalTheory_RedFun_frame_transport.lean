-- Prove2me | solution 1 for GlobalTheory.RedFun.frame_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:31:23.059994+00:00
-- url     : https://prove2.me/submissions/01bf63ff-4fcf-42c7-ae48-5fa21eb0a769

import Mathlib
import Definitions.hex_a8.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardLeOfSpan
import Definitions.hex_5e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsExactFunctorPhiGammaOfFrames

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RedFun
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps GlobalTheory.Present GlobalTheory.RedFun Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct
variable {k : Type} [Field k] {Rk : Type} [CommRing Rk] [Algebra k Rk] {κ : k⸨X⸩ →+* Rk}
namespace GlobalTheory.RedFun
theorem _root_.solution {ε ε' : Rk} {m m' : ℕ} {β : Vc k m →+ Rk ⊗[k] (Fin m → k)}
    {β' : Vc k m' →+ Rk ⊗[k] (Fin m' → k)} (h : IsFrame κ ε β) (h' : IsFrame κ ε' β')
    (T : Rk ⊗[k] (Fin m → k) →+ Rk ⊗[k] (Fin m' → k)) (s : k⸨X⸩ → k⸨X⸩)
    (hT : ∀ c y, T (κ c • y) = κ (s c) • T y) (hst : ∀ x, ∃ y, β' y = T (β x)) :
    ∃ u : Vc k m →+ Vc k m', (∀ x, β' (u x) = T (β x)) ∧ ∀ c x, u (c • x) = s c • u x := by
  choose u hu using hst
  refine ⟨AddMonoidHom.mk' u fun x y => h'.1 ?_, hu, fun c x => h'.1 ?_⟩
  · rw [map_add, hu, hu, hu, map_add, map_add]
  · change β' (u _) = β' (s c • u x)
    rw [h'.2.1, hu, hu, h.2.1, hT]
end GlobalTheory.RedFun
