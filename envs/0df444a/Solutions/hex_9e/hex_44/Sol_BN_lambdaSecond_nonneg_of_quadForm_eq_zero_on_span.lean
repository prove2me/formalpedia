-- Prove2me | solution 1 for BN.lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:15:55.516156+00:00
-- url     : https://prove2.me/submissions/92ffee51-a250-482b-9a1a-70449d9d2b9f

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_5d.hex_9f.Thm_BN_lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian)
    [Nontrivial n] {i j : n} (hij : i ≠ j)
    (h0 : ∀ x : n → ℝ,
      x ∈ Submodule.span ℝ ({Pi.single i (1 : ℝ), Pi.single j 1} : Set (n → ℝ)) →
        x ⬝ᵥ A *ᵥ x = 0) :
    0 ≤ lambdaSecond hA := by
  refine lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg hA hij ?_
  rintro _ ⟨x, hxW, -, rfl⟩
  simp [h0 x hxW]
end BN
