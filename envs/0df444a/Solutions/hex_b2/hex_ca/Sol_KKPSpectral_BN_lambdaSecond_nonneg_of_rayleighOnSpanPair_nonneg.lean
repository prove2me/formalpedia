-- Prove2me | solution 1 for KKPSpectral.BN.lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:52:17.773897+00:00
-- url     : https://prove2.me/submissions/7b5594d5-7d96-4f98-a937-e261d1b851ad

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_dc.hex_ea.Thm_KKPSpectral_BN_nonempty_rayleighOnSpanPair
public import Theorems.hex_6c.hex_00.Thm_KKPSpectral_BN_lambdaSecond_ge_sInf_span_single_pair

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
    (hnn : ∀ t ∈ rayleighOnSpanPair A i j, 0 ≤ t) :
    0 ≤ lambdaSecond hA :=
  (le_csInf nonempty_rayleighOnSpanPair hnn).trans
    (lambdaSecond_ge_sInf_span_single_pair hA hij)
end BN
