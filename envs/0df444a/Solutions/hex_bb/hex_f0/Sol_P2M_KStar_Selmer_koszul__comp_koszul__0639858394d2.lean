-- Prove2me | solution 1 for P2M_KStar_Selmer_koszul__comp_koszul__0639858394d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:59.888852+00:00
-- url     : https://prove2.me/submissions/bd834d1b-07cd-44e9-b891-62e46b1d795a

import Mathlib
import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace KStar.Selmer
theorem _root_.solution (a b : M →ₗ[R] M) (h : a ∘ₗ b = b ∘ₗ a) :
    koszul₁ a b ∘ₗ koszul₀ a b = 0 := by
  ext x
  have := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply] at this
  simp [koszul₀, koszul₁, this]
end KStar.Selmer
