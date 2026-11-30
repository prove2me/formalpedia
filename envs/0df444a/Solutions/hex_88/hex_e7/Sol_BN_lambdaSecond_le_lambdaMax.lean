-- Prove2me | solution 1 for BN.lambdaSecond_le_lambdaMax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:28.651292+00:00
-- url     : https://prove2.me/submissions/cad071e7-d5e9-4f26-8a43-5b704dacff6f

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
theorem _root_.solution (hA : A.IsHermitian) [Nontrivial n] :
    lambdaSecond hA ≤ lambdaMax hA :=
  hA.eigenvalues₀_antitone (Fin.zero_le _)
end BN
