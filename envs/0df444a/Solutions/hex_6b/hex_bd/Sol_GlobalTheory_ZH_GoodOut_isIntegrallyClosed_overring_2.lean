-- Prove2me | solution 2 for GlobalTheory.ZH.GoodOut.isIntegrallyClosed_overring
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:19.672485+00:00
-- url     : https://prove2.me/submissions/cbc13651-afa9-4ee1-9d9c-28b4e23a0fac

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreOfAffine
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EndoLbIsoSymmetryHypothesisExtendNormalModel
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValFGeneric
import Definitions.hex_b9.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSecOnPowerOfLocalBases
import Definitions.hex_44.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjSpaceMapOfLocalSectionsNoCommonZero
import Definitions.hex_33.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionProjSpaceOfSections
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
import Definitions.hex_a1.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ClosureZmodPowEqTopOfMeetsTorsionCosets
import Definitions.hex_28.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSectionOfBaseProductSection
import Definitions.hex_f0.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMemNonzeroLocusFibreOfSecBasis
import Definitions.hex_db.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGoodTorsionTranslateOfSection
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalThetaSectionFibreNonzero
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_bc.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOperators
import Definitions.hex_cf.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueHomExtensionSemiAbelian
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_19.hex_da.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTransfer
import Definitions.hex_07.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PolPull
import Definitions.hex_0b.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIntegrallyClosedOverring
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GoodOut
open GlobalTheory.Points
namespace GlobalTheory.ZH.GoodOut
theorem _root_.solution {o Ω : Type} [CommRing o] [IsDedekindDomain o] [Field Ω] [Algebra o Ω]
    [IsFractionRing o Ω] (R : Subalgebra o Ω) : IsIntegrallyClosed R := by
  have hfr : IsFractionRing R Ω := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := o) z
    exact ⟨algebraMap o R a, algebraMap o R b, h.symm⟩
  refine (isIntegrallyClosed_iff Ω).2 fun {x} hx => ?_
  let I : Ideal R := (LinearMap.range (Algebra.linearMap R Ω)).comap (LinearMap.toSpanSingleton R Ω x)
  by_contra hn
  have hI : I ≠ ⊤ := fun h => hn (by
    obtain ⟨a, ha⟩ : (1 : R) ∈ I := h ▸ Submodule.mem_top
    exact ⟨a, ha.trans (one_smul _ _)⟩)
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let p : Ideal o := m.comap (algebraMap o R)
  have hp : p.IsPrime := Ideal.comap_isPrime _ _
  have hp' : ∀ y : Ω, ∃ a s : o, s ∉ p ∧ (y = algebraMap o Ω a * (algebraMap o Ω s)⁻¹ ∨
      y⁻¹ = algebraMap o Ω a * (algebraMap o Ω s)⁻¹) := fun y => by
    by_cases h0 : p = ⊥
    · obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := o) y
      exact ⟨a, b, h0 ▸ nonZeroDivisors.ne_zero hb, Or.inl (h.symm.trans (div_eq_mul_inv _ _))⟩
    · let V := Localization.subalgebra.ofField Ω p.primeCompl p.primeCompl_le_nonZeroDivisors
      have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain o h0 V
      rcases ValuationRing.isInteger_or_isInteger V y with ⟨⟨_, a, s, hs, rfl⟩, h⟩ | ⟨⟨_, a, s, hs, rfl⟩, h⟩
      · exact ⟨a, s, hs, Or.inl h.symm⟩
      · exact ⟨a, s, hs, Or.inr h.symm⟩
  have := hm.isPrime
  let T := Localization.subalgebra.ofField Ω m.primeCompl m.primeCompl_le_nonZeroDivisors
  have : ValuationRing T := (ValuationRing.iff_isInteger_or_isInteger T Ω).2 fun y => by
    obtain ⟨a, s, hs, h⟩ := hp' y
    exact h.imp (fun h => ⟨⟨y, algebraMap o R a, algebraMap o R s, hs, h⟩, rfl⟩)
      (fun h => ⟨⟨y⁻¹, algebraMap o R a, algebraMap o R s, hs, h⟩, rfl⟩)
  obtain ⟨⟨_, a, s, hs, rfl⟩, h⟩ := IsIntegrallyClosed.isIntegral_iff.1 (hx.tower_top (A := T))
  refine hs (hIm ⟨a, ?_⟩)
  have hs0 : algebraMap R Ω s ≠ 0 := fun e => hs ((show s = 0 from Subtype.ext e) ▸ m.zero_mem)
  show algebraMap R Ω a = s • x
  rw [← h, Algebra.smul_def]
  show _ = algebraMap R Ω s * (algebraMap R Ω a * (algebraMap R Ω s)⁻¹)
  field_simp
end GlobalTheory.ZH.GoodOut
