-- Prove2me | solution 3 for LateralTheory.EtaleFoundations.EvDeltaPf.sec_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:25:58.053016+00:00
-- url     : https://prove2.me/submissions/dc876812-8d5b-4d4e-adf9-d603684fdc30

import Definitions.hex_19.hex_e9.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationCoboundaryFormula
import Definitions.hex_c0.hex_f2.Def_Development_EtaleCohomology_TateTwists_EtaleChainCochainEvalDifferentialFormulaHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.EvDeltaPf
variable {R : Type} [CommRing R]
theorem solution {F G H : Shv R} (f : F ⟶ G) (g : G ⟶ H) (U : Scheme.{0}) (x : Sec F U) : Sec.map (f ≫ g) x = Sec.map g (Sec.map f x) := by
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
  | (try unfold Sec.map; first | rfl | ring | abel | norm_num | simp_all | grind)
