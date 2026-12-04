-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.isPhiTranslate_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:40:44.731483+00:00
-- url     : https://prove2.me/submissions/d35571b8-f79b-420d-90a0-852c437e33f1

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_ConstFam_sval_resF
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {D F} {j : ℕ} {q : QkPt D F j}
  {v : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F q.g.b) (DegPre.lineε j))} {α : D.X}
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (hG : GlobalFnsSt) (hv : v.IsGen) (s : SecBMod D j α) (t : SecBMod D j (α + q.y)) :
    IsPhiTranslate D F j q v α s t ↔ ∀ (T : Over (Spec (CommRingCat.of R))) (ρ : T ⟶ DegPre.BF D F) (z : T.left) (J),
      Good D.P.L z J → sval t (ρ ≫ DegPre.prB D F).left z J =
        sval s (ρ ≫ DegPre.trPt D F q.g.b ≫ DegPre.prB D F).left z J *
          (uVal D F j α q.g.b ρ z J * val (LB.mulGen D.P.L _ _ _ _ (q.g.s α) v) (ρ ≫ fst _ _).left z J).val := by
  obtain ⟨⟨u, hu, hc⟩, hval⟩ := gen_phi hG q v hv α
  constructor
  · intro H T ρ z J hJ
    have e := (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).1 (H u hu hc) _ ρ.left z J hJ
    rw [sval_resF _ _ _ _ hJ, sval_resF _ _ _ _ hJ, hval u hu hc T ρ z J hJ, Category.assoc] at e
    exact e
  · intro H u hu hc
    refine (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u).2 fun y J hJ => ?_
    have e := H _ (𝟙 _) y J hJ
    rw [← hval u hu hc _ (𝟙 _) y J hJ] at e
    rw [sval_resF _ _ _ _ hJ, sval_resF _ _ _ _ hJ, Category.assoc]
    exact e
end GlobalTheory.ThetaTranslate
