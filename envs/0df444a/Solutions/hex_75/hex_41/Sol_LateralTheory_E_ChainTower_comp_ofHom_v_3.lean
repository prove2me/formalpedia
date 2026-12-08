-- Prove2me | solution 3 for LateralTheory.E.ChainTower.comp_ofHom_v
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:13:12.237122+00:00
-- url     : https://prove2.me/submissions/e7dfeb07-0519-4777-9bc2-e0fb752113b9

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
theorem solution {A B M : CochainComplex C ℤ} (φ : A ⟶ B) {n : ℤ} (z : Cochain B M n) (p q : ℤ) (h : p + n = q) :
    ((Cochain.ofHom φ).comp z (zero_add n)).v p q h = φ.f p ≫ z.v p q h := by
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
  | (try unfold Cochain.ofHom; try unfold comp; try unfold zero_add; first | rfl | omega | ring | norm_num | simp_all | grind)
