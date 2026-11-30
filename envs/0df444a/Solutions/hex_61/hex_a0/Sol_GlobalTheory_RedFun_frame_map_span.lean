-- Prove2me | solution 1 for GlobalTheory.RedFun.frame_map_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:34:20.069923+00:00
-- url     : https://prove2.me/submissions/9f1605c5-b670-4c2a-85be-7869b5ab3bd9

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
theorem _root_.solution {m m' : ℕ} (β : Vc k m →+ Rk ⊗[k] (Fin m → k))
    (β' : Vc k m' →+ Rk ⊗[k] (Fin m' → k))
    (T : Rk ⊗[k] (Fin m → k) →+ Rk ⊗[k] (Fin m' → k)) (s : Rk → Rk)
    (hT : ∀ r y, T (r • y) = s r • T y) (u : Vc k m → Vc k m') (hu : ∀ x, β' (u x) = T (β x))
    {y} (hy : y ∈ Submodule.span Rk (Set.range β)) : T y ∈ Submodule.span Rk (β' '' Set.range u) := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨x, rfl⟩ := hy; exact Submodule.subset_span ⟨u x, ⟨x, rfl⟩, hu x⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul w y _ hy => rw [hT]; exact Submodule.smul_mem _ _ hy
end GlobalTheory.RedFun
