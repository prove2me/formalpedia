-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.resF_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:35:52.738043+00:00
-- url     : https://prove2.me/submissions/9a2ad1c6-dbef-4f05-af18-29fb6eff51fa

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_e4.hex_85.Thm_GlobalTheory_ConstFam_noetherianSpace_B
import Theorems.hex_b0.hex_0c.Thm_GlobalTheory_FieldBaseChange_IsExtension_exists_sum
import Theorems.hex_23.hex_51.Thm_GlobalTheory_FieldBaseChange_isExtension_pullOver
import Theorems.hex_be.hex_50.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_GC_fam__eq_3a137bedd551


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
variable {k : Type} [Field k] {D : DegPre k} {k₀ : Type} [Field k₀] [Algebra (FractionRing k) k₀]
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (hk₀ : Function.Surjective (toF (R := k) k₀)) (j : ℕ) (α : D.X) :
    Function.Surjective (resF D k₀ j α) := by
  let _ : Algebra k k₀ := (toF (R := k) k₀).toAlgebra
  have := noetherianSpace_B D
  have ha : IsExtension (K := k) (F := k₀) (resF D k₀ j α) :=
    isExtension_pullOver (isPullback_prB D k₀) D.P.isLB _ (GC.famφ_eq D k₀ α)
  intro t
  obtain ⟨n, c, s, rfl⟩ := ha.exists_sum t
  choose c' hc' using fun i => hk₀ (c i)
  exact ⟨∑ i, c' i • s i, by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_smulₛₗ, hc']⟩
end GlobalTheory.ThetaTranslate
