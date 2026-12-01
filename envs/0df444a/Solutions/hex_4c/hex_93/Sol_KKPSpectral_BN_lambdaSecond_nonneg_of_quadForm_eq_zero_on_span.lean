-- Prove2me | solution 1 for KKPSpectral.BN.lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:52:53.947382+00:00
-- url     : https://prove2.me/submissions/de20b83a-78b8-4bb7-9a29-217e449175d7

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_b2.hex_ca.Thm_KKPSpectral_BN_lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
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
