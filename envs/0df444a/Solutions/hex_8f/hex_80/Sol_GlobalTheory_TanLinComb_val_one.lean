-- Prove2me | solution 1 for GlobalTheory.TanLinComb.val_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T01:00:25.097761+00:00
-- url     : https://prove2.me/submissions/b3f999e8-90de-4bb6-b412-14a30b727df3

import Mathlib
import Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPolAVSectionInverseImage
import Definitions.hex_56.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToricPeriodBlockIsSymm
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_3d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLieBasisOfHolUnif
import Definitions.hex_31.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentVectorOfDualPointAdditiveLieComb
import Theorems.hex_86.hex_b8.Thm_GlobalTheory_TanLinComb_valR_spMap_comp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MBLow.Cl Matrix
noncomputable section
open GlobalTheory GlobalTheory.TanLinComb
variable {R : Type} [CommRing R] [IsDomain R] [Algebra (FractionRing R) ℂ]
variable {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.TanLinComb
theorem _root_.solution (U : (TF (R := R) ℂ ⊗ G).left.Opens) (f : Γ((TF (R := R) ℂ ⊗ G).left, U)) (h0 : ⊤ ≤ x0 G ⁻¹ᵁ U) :
    valR (L (1 : TP R (DualNumber ℂ) ⟶ G)).left U f = TrivSqZeroExt.inl (valF (x0 G) U f) := by
  have e : L (1 : TP R (DualNumber ℂ) ⟶ G) = toTF (DualNumber ℂ) ≫ lift (𝟙 _) (1 : TF (R := R) ℂ ⟶ G) := by
    rw [comp_lift, Category.comp_id, MonObj.comp_one]
  rw [e, Over.comp_left]
  show valR (spMap (algebraMap ℂ (DualNumber ℂ)) ≫ x0 G) U f = _
  rw [valR_spMap_comp _ _ U h0, valF, dif_pos h0, TrivSqZeroExt.algebraMap_eq_inl]
  rfl
end GlobalTheory.TanLinComb
