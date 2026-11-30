-- Prove2me | solution 1 for GlobalTheory.FormalPoint.val_t_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:12:53.347804+00:00
-- url     : https://prove2.me/submissions/28ba2594-0bcf-45f1-a1af-370a84968df0

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_96.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsUniqueFactorCompletedStalkOfMap
import Definitions.hex_91.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueAlgEquivOfCompatibleQuotient
import Definitions.hex_b2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPushoutQuotientMap
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FormalPoint
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
variable (c : GtCoord I D e G)
variable {Z : Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))}
namespace GlobalTheory.FormalPoint
theorem _root_.solution (χ : D.X) (τ : Z ⟶ WeightPf.Te D I e) (y : Z ⟶ thickObj R I e G)
    {W : Scheme.{0}} (r : W ⟶ Z.left) {z : W} {J} (hJ : Good D.P.L z J) :
    val (c.t χ) (r ≫ ((τ ≫ c.i) * y).left) z J =
      gm (r ≫ τ.left) z ⊤ (charUnit _ D.X χ) * val (c.t χ) (r ≫ y.left) z J := by
  have h := val_corr hJ (c.t_weight χ) (r ≫ (lift τ y).left)
  have e₁ : lift τ y ≫ WeightPf.act c = (τ ≫ c.i) * y := by
    have h1 : WeightPf.act c = (fst (WeightPf.Te D I e) (thickObj R I e G) ≫ c.i) * snd _ _ := rfl
    rw [h1, MonObj.comp_mul, lift_fst_assoc, lift_snd]
  have e₂ : (r ≫ (lift τ y).left) ≫ (WeightPf.act c).left = r ≫ ((τ ≫ c.i) * y).left := by
    rw [Category.assoc, ← Over.comp_left, e₁]
  have e₃ : (r ≫ (lift τ y).left) ≫ (snd (WeightPf.Te D I e) (thickObj R I e G)).left = r ≫ y.left := by
    rw [Category.assoc, ← Over.comp_left, lift_snd]
  have e₄ : (r ≫ (lift τ y).left) ≫ (fst (WeightPf.Te D I e) (thickObj R I e G)).left = r ≫ τ.left := by
    rw [Category.assoc, ← Over.comp_left, lift_fst]
  rw [← e₂, ← e₃, ← e₄]
  refine (val_pull hJ _ _ _).symm.trans (h.trans ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) ?_ (val_pull hJ _ _ _))))
  exact (gm_res _ z _ (hJ.mem (PEmpty.elim : PEmpty → (_ ⟶ D.P.A.left)) _) _).trans
    (gm_pull _ _ z ⊤ trivial _)
end GlobalTheory.FormalPoint
