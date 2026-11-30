-- Prove2me | solution 1 for Nikodym.LowerBound.finiteType_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:04:44.811908+00:00
-- url     : https://prove2.me/submissions/2c6486f0-c8e5-48c7-8a69-2b543a3c2804

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
omit [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution : Algebra.FiniteType K (MvPolynomial (Fin d) K ⧸ I) := inferInstance
end Nikodym.LowerBound
