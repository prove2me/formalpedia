-- Prove2me | solution 1 for GlobalTheory.CMNorm.span_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:48:54.466534+00:00
-- url     : https://prove2.me/submissions/4880df5e-a46c-451e-b974-0caa6ba784a4

import Mathlib
import Definitions.hex_6e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateLinearTensorModuleDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CMNorm
open Matrix
variable {A R Λ : Type} [CommRing A] [CommRing R] [CommRing Λ] [Algebra A R]
namespace GlobalTheory.CMNorm
theorem _root_.solution (ι : Λ →+* R) (hspan : Submodule.span A (Set.range ι) = ⊤) {p : R → Prop}
    (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y)) (hsmul : ∀ (a : A) x, p x → p (a • x))
    (hι : ∀ a, p (ι a)) (r : R) : p r := by
  let S : Submodule A R :=
    { carrier := {r | p r}
      add_mem' := fun {x y} hx hy => hadd x y hx hy
      zero_mem' := h0
      smul_mem' := fun a x hx => hsmul a x hx }
  have hle : Submodule.span A (Set.range ι) ≤ S :=
    Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hι a)
  exact hle (hspan ▸ Submodule.mem_top)
end GlobalTheory.CMNorm
