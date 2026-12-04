-- Prove2me | solution 1 for GlobalTheory.SymLin.exists_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:31:59.580677+00:00
-- url     : https://prove2.me/submissions/95d7e621-4052-41e8-ab16-d94d500a16ff

import Mathlib
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_79.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEquivalenceFiniteEtaleBaseChangeResidueField
import Definitions.hex_43.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSymmetricLinearisationSquareDiagonalBundle
import Theorems.hex_0c.hex_1f.Thm_GlobalTheory_SymLin_exists_sqrt_one
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.SymLin
namespace GlobalTheory.SymLin
theorem _root_.solution (n : ℕ) : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (a : Fin n → Rˣ),
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : Algebra R R₁), (Module.Finite R R₁ ∧ Algebra.Etale R R₁ ∧
      Module.FaithfullyFlat R R₁) ∧ ∀ i, ∃ b : R₁, b ^ 2 = algebraMap R R₁ (a i) := by
  induction n with
  | zero => exact fun R _ _ a =>
      ⟨R, inferInstance, inferInstance, ⟨inferInstance, inferInstance, inferInstance⟩, fun i => i.elim0⟩
  | succ n ih =>
    intro R _ _ a
    obtain ⟨R₁, _, _, ⟨h₁, h₂, h₃⟩, b, hb⟩ := exists_sqrt_one R (a 0)
    letI : Algebra ℚ R₁ := ((algebraMap R R₁).comp (algebraMap ℚ R)).toAlgebra
    obtain ⟨R₂, _, _, ⟨k₁, k₂, k₃⟩, hc⟩ := ih R₁ fun i => Units.map (algebraMap R R₁).toMonoidHom (a i.succ)
    letI : Algebra R R₂ := ((algebraMap R₁ R₂).comp (algebraMap R R₁)).toAlgebra
    have : IsScalarTower R R₁ R₂ := IsScalarTower.of_algebraMap_eq' rfl
    refine ⟨R₂, inferInstance, inferInstance, ⟨Module.Finite.trans R₁ R₂, Algebra.Etale.comp R R₁ R₂,
      Module.FaithfullyFlat.trans R R₁ R₂⟩, fun i => ?_⟩
    refine Fin.cases ⟨algebraMap R₁ R₂ b, by rw [← map_pow, hb]; rfl⟩ (fun i => hc i) i
end GlobalTheory.SymLin
