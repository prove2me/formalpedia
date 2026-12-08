-- Prove2me | solution 3 for LateralTheory.E.LeafTensFactorPf.secMap_nat
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:25:18.70134+00:00
-- url     : https://prove2.me/submissions/a8f0ea3c-7c50-4437-9be0-51f3d5d43261

import Definitions.hex_61.hex_f6.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairHtpyPf
import Definitions.hex_ba.hex_13.Def_Development_EtaleCohomology_TateTwists_EtaleTensorHomDescendsAlongTensorPairing
import Definitions.hex_1e.hex_4d.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensFactorPf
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
open scoped TensorProduct DirectSum
open LateralTheory LateralTheory.E LateralTheory.E.LeafTensFactorPf
theorem solution {R : Type} [CommRing R] {F G : Shv R} (f : F ⟶ G) {V U : Scheme.{0}} (g : V ⟶ U) (y : Sec F U) :
    Sec.res g (Sec.map f y) = Sec.map f (Sec.res g y) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Sec.res; try unfold Sec.map; first | rfl | ring | abel | norm_num | simp_all | grind)
