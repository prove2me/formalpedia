-- Prove2me | solution 1 for P2M_BN_adjacencyEigenvalues__antitone_d437ce07cc5f
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:13:26.813157+00:00
-- url     : https://prove2.me/submissions/d9ea0b69-62e3-47a4-9bd6-3f36839d2b31

import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_c3.hex_0d.Def_BN_Definition

set_option autoImplicit true
open BN
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BN
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (adjacencyEigenvalues₀ G) :=
  (G.isHermitian_adjMatrix ℝ).eigenvalues₀_antitone
end BN
