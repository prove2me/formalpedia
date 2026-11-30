-- Prove2me | solution 1 for P2M_BN_eigs__antitone_2cd9c935d584
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:04:12.956831+00:00
-- url     : https://prove2.me/submissions/02d3dc3f-62e3-4429-a1c4-eddce8a4ed0b

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum

set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution (hA : A.IsHermitian) : Antitone (eigs₀ hA) :=
  hA.eigenvalues₀_antitone
end BN
