-- Prove2me | solution 1 for GlobalTheory.MatrixBundle.pull_pairCls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:16:35.331663+00:00
-- url     : https://prove2.me/submissions/c771baf3-647d-4bc6-a0de-13c838006bcb

import Mathlib
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_6a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLinComb
import Definitions.hex_fa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfUnimodular
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.MatrixBundle
open CechPic
variable {S : Scheme.{0}} {A G : Over S} {n : ℕ}
namespace GlobalTheory.MatrixBundle
theorem _root_.solution (p : Pic (A ⊗ A).left) {T T' : Over S} (h : T' ⟶ T) (x y : T ⟶ A) :
    pull h.left (pairCls p x y) = pairCls p (h ≫ x) (h ≫ y) := by
  rw [pairCls, ← pull_comp, ← Over.comp_left, comp_lift]; rfl
end GlobalTheory.MatrixBundle
