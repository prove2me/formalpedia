-- Prove2me | solution 1 for KKPSpectral.BN.lambdaSecond_ge_sInf_span_single_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:41.652154+00:00
-- url     : https://prove2.me/submissions/ee873055-1b31-4e65-a655-8f24451da0ed

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_67.hex_01.Thm_KKPSpectral_BN_dotProduct_mulVec_le_lambdaSecond_of_orthogonal
public import Theorems.hex_03.hex_bf.Thm_KKPSpectral_BN_exists_l2_mem_span_single_pair_orthogonal
public import Theorems.hex_d2.hex_c3.Thm_KKPSpectral_BN_bddBelow_rayleighOnSpanPair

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
    [Nontrivial n] {i j : n} (hij : i ≠ j) :
    sInf (rayleighOnSpanPair A i j) ≤ lambdaSecond hA := by
  obtain ⟨x, hxW, hx1, horth⟩ := exists_l2_mem_span_single_pair_orthogonal hA hij
  have hxle := dotProduct_mulVec_le_lambdaSecond_of_orthogonal hA hx1 horth
  have hmem : x ⬝ᵥ A *ᵥ x ∈ rayleighOnSpanPair A i j := ⟨x, hxW, hx1, rfl⟩
  exact (csInf_le bddBelow_rayleighOnSpanPair hmem).trans hxle
end BN
