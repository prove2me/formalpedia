-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.MSplitAlg.hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:25:17.561416+00:00
-- url     : https://prove2.me/submissions/5e57df06-ca8f-4d61-b484-39709940edda

import Mathlib
import Definitions.hex_c5.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSplitDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {R κ : Type} [CommRing R] (P : κ → R[X]) (n : ℕ)
namespace UpperTheory.V.AlgebraTools
namespace MSplitAlg
theorem _root_.solution {A : Type} [CommRing A] [Algebra R A] {f g : MSplitAlg P n →ₐ[R] A}
    (h : ∀ j i, f (MSplitAlg.root P n j i) = g (MSplitAlg.root P n j i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun p => h p.1 p.2)
end MSplitAlg
end UpperTheory.V.AlgebraTools
