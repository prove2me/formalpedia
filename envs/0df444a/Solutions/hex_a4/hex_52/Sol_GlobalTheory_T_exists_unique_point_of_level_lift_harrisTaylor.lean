-- Prove2me | solution 1 for GlobalTheory.T.exists_unique_point_of_level_lift_harrisTaylor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:22:41.352974+00:00
-- url     : https://prove2.me/submissions/bdb6ba45-84d4-4ed3-bb0b-fe080be5bb09

import Mathlib
import Definitions.hex_46.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePointOfLevelLiftHarrisTaylor
import Definitions.hex_b7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPosOfCoprime
import Definitions.hex_20.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePointOfLevelLiftHarrisTaylorStatement
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_88.hex_bb.Thm_GlobalTheory_UPel_HT_OfLift_ofLift
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (D : Datum p) (R : Type) [CommRing R] (b : Base D R) (N N' : ℕ), 3 ≤ N → ∀ (hd : N ∣ N') (hc : N'.Coprime p) (M : Model b N) (M' : Model b N') (π : M'.X ⟶ M.X), π ≫ M.s = M'.s → ∀ (om : ObjMap (M'.univ.forget N hd hc) M.univ π) (T : Over M.X) (lv : D.La → (T ⟶ M.univ.A)), IsLift M.univ N' T lv → ∃ g : T.left ⟶ M'.X, g ≫ π = T.hom ∧ ∀ a, (lv a).left = g ≫ (M'.univ.eta a).left ≫ om.φ := by
  first | exact @GlobalTheory.UPel.HT.OfLift.ofLift | exact GlobalTheory.UPel.HT.OfLift.ofLift | (intros; apply GlobalTheory.UPel.HT.OfLift.ofLift <;> assumption)
end _root_.GlobalTheory.T
