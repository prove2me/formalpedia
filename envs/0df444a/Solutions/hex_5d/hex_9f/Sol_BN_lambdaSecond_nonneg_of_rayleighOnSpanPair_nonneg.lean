-- Prove2me | solution 1 for BN.lambdaSecond_nonneg_of_rayleighOnSpanPair_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:09:22.836394+00:00
-- url     : https://prove2.me/submissions/81a209b6-8f1f-4ba6-95cf-c2dbcb5757b0

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_eb.hex_9c.Thm_BN_nonempty_rayleighOnSpanPair
import Theorems.hex_20.hex_4e.Thm_BN_lambdaSecond_ge_sInf_span_single_pair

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
    (hnn : ∀ t ∈ rayleighOnSpanPair A i j, 0 ≤ t) :
    0 ≤ lambdaSecond hA :=
  (le_csInf nonempty_rayleighOnSpanPair hnn).trans
    (lambdaSecond_ge_sInf_span_single_pair hA hij)
end BN
