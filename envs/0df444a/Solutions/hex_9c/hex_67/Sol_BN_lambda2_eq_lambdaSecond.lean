-- Prove2me | solution 1 for BN.lambda2_eq_lambdaSecond
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:35:24.288206+00:00
-- url     : https://prove2.me/submissions/6aab82e5-1703-42d5-800d-c6eab9470b34

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace

set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution [Nontrivial V] :
    lambda2 G = lambdaSecond (G.isHermitian_adjMatrix ℝ) :=
  rfl
end BN
