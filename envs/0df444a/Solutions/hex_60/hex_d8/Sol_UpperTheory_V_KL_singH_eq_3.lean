-- Prove2me | solution 3 for UpperTheory.V.KL.singH_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:28.018987+00:00
-- url     : https://prove2.me/submissions/c4186161-d707-4d09-a858-25488ea07c96

import Definitions.hex_07.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_StabDirectedSystem
import Definitions.hex_34.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_IsAcyclicSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory unitInterval
open scoped Topology
open UpperTheory UpperTheory.V UpperTheory.V.KL
theorem solution (X : TopCat.{0}) (n : ℕ) :
    singH X n = ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj ZZ).obj X := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold singH; try unfold AlgebraicTopology.singularHomologyFunctor; try unfold ModuleCat; first | rfl | omega | ring | norm_num | simp_all | grind)
