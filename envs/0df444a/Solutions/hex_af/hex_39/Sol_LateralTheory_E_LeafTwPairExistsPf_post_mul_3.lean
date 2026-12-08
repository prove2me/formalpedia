-- Prove2me | solution 3 for LateralTheory.E.LeafTwPairExistsPf.post_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:47:56.659341+00:00
-- url     : https://prove2.me/submissions/ecbd945c-09a8-4e1e-893d-902409feb474

import Definitions.hex_7c.hex_00.Def_Development_EtaleCohomology_EtaleSheaves_CupProductRingLaws
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_16.hex_c2.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwPairExistsPf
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafTwPairExistsPf
variable {R : Type} [CommRing R]
theorem solution {I J K K' : Cx R} (μ : Pair I J K) (u : K ⟶ K') (U : Scheme.{0}) (s t w : ℤ) (h : s + t = w)
    (a : Sec (I.X s) U) (b : Sec (J.X t) U) : (post μ u).mul U s t w h a b = Sec.map (u.f w) (μ.mul U s t w h a b) := by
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
  | (try unfold post; try unfold mul; try unfold Sec.map; first | rfl | omega | ring | norm_num | simp_all | grind)
