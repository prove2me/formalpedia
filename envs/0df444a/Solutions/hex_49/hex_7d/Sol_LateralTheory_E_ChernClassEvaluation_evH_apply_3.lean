-- Prove2me | solution 3 for LateralTheory.E.ChernClassEvaluation.evH_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:40:47.146464+00:00
-- url     : https://prove2.me/submissions/67b64a2e-aa5e-4db3-8823-ed60a2aae530

import Definitions.hex_ed.hex_d5.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassExistence
import Definitions.hex_89.hex_cc.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassEvaluation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ChernClassEvaluation
variable {R : Type} [CommRing R]
theorem solution {A B : Shv R} (U : Scheme.{0}) (y : Sec A U) (f : A ⟶ B) :
    (f.hom.app (op U)).hom y = evH U y f := by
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
  | (try unfold f.hom.app; try unfold evH; first | rfl | simp_all | ring | omega | grind | aesop)
