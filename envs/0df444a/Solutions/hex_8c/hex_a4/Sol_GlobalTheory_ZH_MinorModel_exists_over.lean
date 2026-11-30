-- Prove2me | solution 1 for GlobalTheory.ZH.MinorModel.exists_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:33:59.490819+00:00
-- url     : https://prove2.me/submissions/c454c23c-794f-49c0-a52c-b30a2d845da6

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_71.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClassicalPointsRegular
import Definitions.hex_e1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulIsIntegralChart
import Definitions.hex_e5.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedStalkOfRingOn
import Definitions.hex_7a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomExtOfIsOpenImmersion
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoMorphismRestrictOfLocalDominantSections
import Definitions.hex_b3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineOpenRingOnEqAdjoinInv
import Definitions.hex_9b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AddHomExtSingle
import Definitions.hex_4d.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAtTestOfCen
import Definitions.hex_45.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemSupIIffAndHHEqKer
import Definitions.hex_06.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FFTTNeZero
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Definitions.hex_22.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaSystemNormWeightSumLeExpOfTestStatement
import Definitions.hex_f5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsoFreeOrthogonalSupportAndSupISpecializesStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdmissibleAffineModelDividingTupleStatement
import Definitions.hex_44.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormDividingWeightSumEqOfModelPointStatement
import Definitions.hex_72.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOnAdmissibleModelStatement
import Definitions.hex_1d.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightSumDivThetaConstDotProductMemStatement
import Definitions.hex_0e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDualBundleGeneratorsAllThetaTestsStatement
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor
import Definitions.hex_51.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MaximalMinorsRegularAndUnitIffToric
import Definitions.hex_49.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNormalModelThetaTupleMaximalMinors
import Theorems.hex_9f.hex_ee.Thm_GlobalTheory_ZH_MinorModel_neZero_N
import Theorems.hex_b1.hex_a1.Thm_GlobalTheory_ZH_MinorModel_neZero_level
import Theorems.hex_42.hex_7f.Thm_GlobalTheory_ZH_MinorModel_finite_Gam
import Theorems.hex_63.hex_16.Thm_GlobalTheory_ZH_exists_affineOpen_ringOn_eq_adjoin_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.MinorModel
theorem _root_.solution (M : RatModel o Ω) (hn : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme M.Z) (hp : IsProjOver M.s) (hd : M.HasDiv S.th)
    (R' : Subalgebra o Ω) (hR' : R'.FG) : ∃ U₀ : M.Z.Opens, S.Over₀ M U₀ ∧ R' ≤ M.ringOn U₀ := by
  haveI := neZero_N S
  haveI := neZero_level S
  haveI := finite_Gam S
  obtain ⟨s, rfl⟩ := hR'
  haveI : ∀ T : AddSubgroup S.Gam, Finite (T →+ ZMod S.N) := fun T =>
    Finite.of_injective _ DFunLike.coe_injective
  haveI : Finite (AddSubgroup S.Gam) := Finite.of_injective _ SetLike.coe_injective
  have hA : ((s : Set Ω) ∪ (Set.range (fun x => (S.th x)⁻¹) ∪
      ⋃ (T : AddSubgroup S.Gam) (c : T →+ ZMod S.N), Set.range fun k => (S.FF T c k)⁻¹)).Finite :=
    s.finite_toSet.union ((Set.finite_range _).union
      (Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_range _))
  obtain ⟨U₀, a, -, hne, -, -, -, hring, hsub⟩ := exists_affineOpen_ringOn_eq_adjoin_inv o Ω M S.R _ S.fg S.frac hA ⊤
    ⟨genericPoint M.Z, trivial⟩
  refine ⟨U₀, ⟨hn, hp, hd, hne, fun x hx => ?_, fun x _ => hsub (.inr (.inl ⟨x, rfl⟩)), fun T c k _ _ =>
    hsub (.inr (.inr (Set.mem_iUnion.2 ⟨T, Set.mem_iUnion.2 ⟨c, k, rfl⟩⟩)))⟩,
    Algebra.adjoin_le fun x hx => hsub (.inl hx)⟩
  rw [hring]
  exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
end GlobalTheory.ZH.MinorModel
