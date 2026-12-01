-- Prove2me | solution 1 for KKPSpectral.BN.lambda2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:53:29.008362+00:00
-- url     : https://prove2.me/submissions/f6910c92-e15b-4cd2-8de6-d3440efc115c

module
public import Definitions.hex_ed.hex_91.Def_KKPSpectral_BN_Basic_Spectrum
public import Definitions.hex_3c.hex_73.Def_KKPSpectral_BN_Definition
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Definitions.hex_f3.hex_b7.Def_KKPSpectral_BN_Spectral_Interlace
public import Theorems.hex_8e.hex_ed.Thm_KKPSpectral_BN_dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
public import Theorems.hex_4c.hex_93.Thm_KKPSpectral_BN_lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
public import Theorems.hex_c4.hex_eb.Thm_KKPSpectral_BN_mem_span_single_pair_support
public import Theorems.hex_df.hex_3a.Thm_KKPSpectral_BN_lambda2_eq_lambdaSecond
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
theorem _root_.solution [Nontrivial V] (hG : G ≠ ⊤) : 0 ≤ lambda2 G := by
  obtain ⟨i, j, hij, hna⟩ := SimpleGraph.ne_top_iff_exists_not_adj.mp hG
  rw [lambda2_eq_lambdaSecond]
  refine lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
    (G.isHermitian_adjMatrix ℝ) hij fun x hx => ?_
  refine dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge G hij hna ?_
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  exact mem_span_single_pair_support hx hv.1 hv.2
end BN
