-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.sectionLinearAt_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:36.888575+00:00
-- url     : https://prove2.me/submissions/72830b6e-f88e-4250-a449-4adad8bbc47b

import Mathlib
import Definitions.hex_43.hex_97.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_PullbackAffine
import Definitions.hex_d5.hex_88.Def_GroundTheory_ArithmeticGeometry_EtaleCompletion_QcohZariski
import Definitions.hex_92.hex_1a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_PullbackBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits
universe u
noncomputable section
variable {W T U : Scheme.{u}}
theorem solution {X : Scheme.{u}} {P P' : X.Modules} (θ : P ⟶ P')
    (O : X.Opens) (x : Γ(P, O)) : sectionLinearAt θ O x = θ.app O x := by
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
  | (try unfold sectionLinearAt; try unfold app; first | rfl | simp_all | ring | omega | grind | aesop)
