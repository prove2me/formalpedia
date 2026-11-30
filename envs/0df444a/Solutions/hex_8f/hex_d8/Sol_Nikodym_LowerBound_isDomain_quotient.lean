-- Prove2me | solution 1 for Nikodym.LowerBound.isDomain_quotient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:36:25.593062+00:00
-- url     : https://prove2.me/submissions/821bb6f2-9470-42ec-be03-ad03327de422

import Mathlib
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Ideal
variable (K : Type*) [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
namespace Nikodym.LowerBound
theorem _root_.solution : IsDomain (MvPolynomial (Fin d) K ⧸ I) := inferInstance
end Nikodym.LowerBound
