-- Prove2me | solution 2 for GlobalTheory.EtC.CechPts.cechPt_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:14:49.091068+00:00
-- url     : https://prove2.me/submissions/8347900f-6b95-4190-9887-6dedc1da8ecb

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeEtaleModuleSheafHomEquivNaturalSections
import Definitions.hex_3f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeSheafHomValueAtCechNerveSimplexBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CechPts
variable {Y X : Scheme.{0}} (f : Y ⟶ X) (k : ℕ) {Z : Scheme.{0}} (x : Z ⟶ X) (y : Fin (k + 1) → (Z ⟶ Y))
  (h : ∀ i, y i ≫ f = x)
theorem solution : cechPt f k x y h = (cmp f k x y h).app (op Z) (𝟙 Z) := by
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
  | (try unfold cechPt; try unfold cmp; try unfold app; first | rfl | ring | abel | norm_num | simp_all | grind)
