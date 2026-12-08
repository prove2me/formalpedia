-- Prove2me | solution 3 for Formalism.HermitianLatticeCounting.P.Icc_eq_Ico_add_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:33:35.76264+00:00
-- url     : https://prove2.me/submissions/7ef6a261-060b-484f-b1c7-6fc671c5e6c5

import Definitions.hex_0d.hex_76.Def_Formalism_FlagUnipotentLattices_CardSubmodulesAndLinearEquivBounds
import Definitions.hex_f7.hex_64.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_LatticeSumBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module Matrix Formalism.HermitianLatticeCounting.LatticeSumBounds
open scoped BigOperators ComplexConjugate
open Formalism Formalism.HermitianLatticeCounting Formalism.HermitianLatticeCounting.P
theorem solution (a b : ℕ) : Finset.Icc a b = Finset.Ico a (b + 1) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Finset.Icc; try unfold Finset.Ico; first | rfl | simp_all | ring | omega | grind | aesop)
