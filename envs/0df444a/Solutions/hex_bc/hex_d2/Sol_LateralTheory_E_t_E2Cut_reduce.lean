-- Prove2me | solution 1 for LateralTheory.E.t_E2Cut.reduce
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:51:28.920361+00:00
-- url     : https://prove2.me/submissions/a1fce344-cc23-465f-a897-d55438e31345

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
import Theorems.hex_2c.hex_08.Thm_LateralTheory_E_t_E2Cut_qcqs_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut
namespace LateralTheory.E.t_E2Cut
theorem _root_.solution (H : Hyp) (hD : Desc) (hC : Cover) (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A] (hq : IsUnit (q : A))
    {P : Scheme.{0}} (p : P ⟶ Spec (CommRingCat.of A)) [QuasiCompact p] [QuasiSeparated p]
    (h : ∀ (Z : Scheme.{0}) (h : Z ⟶ P), IsIntegralHom h → AICSch Z → PB q i (h ≫ p)) : PB q i p := by
  refine hD H q i A hq p fun X g hg => ?_
  obtain ⟨_, _⟩ := qcqs_of (g ≫ p)
  refine hC H q i A hq (g ≫ p) fun Z k hk hZ => ?_
  rw [← Category.assoc]
  exact h Z (k ≫ g) inferInstance hZ
end LateralTheory.E.t_E2Cut
