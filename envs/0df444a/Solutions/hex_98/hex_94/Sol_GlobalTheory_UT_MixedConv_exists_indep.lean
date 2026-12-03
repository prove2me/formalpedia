-- Prove2me | solution 1 for GlobalTheory.UT.MixedConv.exists_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:16:35.022231+00:00
-- url     : https://prove2.me/submissions/63729b28-733c-4f68-9e18-3a7f8c88f687

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_80.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_GenCalc
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_bd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ProdSumReindex
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SumFCalculus
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_db.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicSumSectionsOfFiniteSumsOnThickeningsStatement
import Definitions.hex_64.hex_34.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfIndepCombStatement
import Definitions.hex_de.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CrossRelationGivesConvolutionRelation
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_aa.hex_27.Thm_GlobalTheory_Descent_linearIndependent_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.MixedConv
open GlobalTheory.FieldBaseChange
namespace GlobalTheory.UT.MixedConv
theorem _root_.solution {R F : Type} [CommRing R] [IsDomain R] [Field F] [Algebra (FractionRing R) F] {N : Type}
    [Fintype N] (c : N → F) : ∃ (n : ℕ) (β : Fin n → F) (ρ : Fin n → N → R),
      (∀ a : Fin n → R, ∑ m, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (a m)) * β m = 0 →
        ∀ m, a m = 0) ∧
      ∀ ν, c ν = ∑ m, β m * algebraMap (FractionRing R) F (algebraMap R (FractionRing R) (ρ m ν)) := by
  let V := Submodule.span (FractionRing R) (Set.range c)
  have : FiniteDimensional (FractionRing R) V := FiniteDimensional.span_of_finite _ (Set.finite_range c)
  let b := Module.finBasis (FractionRing R) V
  let v : N → V := fun ν => ⟨c ν, Submodule.subset_span ⟨ν, rfl⟩⟩
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R)
    (fun p : Fin (Module.finrank (FractionRing R) V) × N => b.repr (v p.2) p.1)
  choose ρ hρ using hd
  have d₀ : algebraMap R (FractionRing R) d ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R (FractionRing R))).2 (nonZeroDivisors.ne_zero d.2)
  refine ⟨_, fun m => (algebraMap R (FractionRing R) d)⁻¹ • (b m : F), fun m ν => ρ (m, ν), fun a ha m => ?_,
    fun ν => ?_⟩
  · have li := Fintype.linearIndependent_iff.1 (b.linearIndependent.map' V.subtype V.ker_subtype)
      (fun m => algebraMap R (FractionRing R) (a m) * (algebraMap R (FractionRing R) d)⁻¹) (by
        refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) ha
        rw [mul_smul, Algebra.smul_def]; rfl) m
    exact IsFractionRing.injective R (FractionRing R)
      (((mul_eq_zero.1 li).resolve_right (inv_ne_zero d₀)).trans (map_zero _).symm)
  · have e := congrArg V.subtype (b.sum_repr (v ν))
    rw [map_sum] at e
    refine e.symm.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [hρ (m, ν), _root_.mul_comm, ← Algebra.smul_def, ← mul_smul, Algebra.smul_def (d : R), mul_right_comm,
      mul_inv_cancel₀ d₀, _root_.one_mul, map_smul]
    rfl
end GlobalTheory.UT.MixedConv
