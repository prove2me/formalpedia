-- Prove2me | solution 1 for BN.lambda2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:21:40.937841+00:00
-- url     : https://prove2.me/submissions/4afc0192-94d0-4973-bc4c-586fbc06bc07

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_98.hex_02.Thm_BN_dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
import Theorems.hex_9e.hex_44.Thm_BN_lambdaSecond_nonneg_of_quadForm_eq_zero_on_span
import Theorems.hex_cc.hex_b6.Thm_BN_mem_span_single_pair_support
import Theorems.hex_9c.hex_67.Thm_BN_lambda2_eq_lambdaSecond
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
