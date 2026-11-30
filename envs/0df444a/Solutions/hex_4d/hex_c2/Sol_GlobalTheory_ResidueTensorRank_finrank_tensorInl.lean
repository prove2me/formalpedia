-- Prove2me | solution 1 for GlobalTheory.ResidueTensorRank.finrank_tensorInl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:52:40.996086+00:00
-- url     : https://prove2.me/submissions/9884d8c0-3501-4d53-ab4a-033764a7fbe8

import Mathlib
import Definitions.hex_72.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankTensorResidueDegree
import Theorems.hex_56.hex_d4.Thm_GlobalTheory_ResidueTensorRank_finrank_pushout_inl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open GlobalTheory GlobalTheory.ResidueTensorRank
namespace GlobalTheory.ResidueTensorRank
theorem _root_.solution : ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) (T : Scheme.Pullback.Triplet f g), @Module.finrank (X.residueField T.x) T.tensor _ _ T.tensorInl.hom.toModule = g.residueDegree T.y := by
  intro X Y S f g T
  obtain ⟨x, y, s, hx, hy⟩ := T
  subst hy
  have := finrank_pushout_inl (Field.toIsField _) (Field.toIsField _) _ _ _ _ (IsPushout.of_hasPushout ((S.residueFieldCongr hx).inv ≫ f.residueFieldMap x) ((S.residueFieldCongr (rfl : g y = g y)).inv ≫ g.residueFieldMap y))
  refine this.trans ?_
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_inv, Category.id_comp]
  rfl
end GlobalTheory.ResidueTensorRank
