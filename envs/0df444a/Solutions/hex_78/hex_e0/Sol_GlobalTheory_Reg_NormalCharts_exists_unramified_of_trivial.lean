-- Prove2me | solution 1 for GlobalTheory.Reg.NormalCharts.exists_unramified_of_trivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T07:55:34.599863+00:00
-- url     : https://prove2.me/submissions/acc8399b-4123-4170-8d6e-0568dde35f4a

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_c6.hex_07.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_SCharts
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_07.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsAlgebraMapEqOfValVLeOne
import Definitions.hex_9e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsMulEqOfSubfieldClosureEqTop
import Definitions.hex_29.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsExtendOfPowDenom
import Definitions.hex_36.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_InjectiveAlgebraMapOfDvrOfIsIntegral
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
import Definitions.hex_e8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringLeDominatingOfFractionFiel
import Definitions.hex_62.hex_49.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsNormalChartsOfCoveringCharts
import Theorems.hex_56.hex_02.Thm_GlobalTheory_Reg_NormalCharts_mem_range_iff_vV_nonneg
import Theorems.hex_64.hex_ef.Thm_GlobalTheory_Reg_NormalCharts_vV_of_irreducible
import Theorems.hex_3b.hex_7f.Thm_GlobalTheory_Reg_NormalCharts_exists_corestrict
import Theorems.hex_05.hex_48.Thm_GlobalTheory_Reg_NormalCharts_exists_ramification
import Theorems.hex_3f.hex_57.Thm_GlobalTheory_BaseChangeComponents_incl_tmul
import Theorems.hex_94.hex_c4.Thm_GlobalTheory_DVRBaseChange_exists_unramified_extension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BaseChangeComponents.incl_tmul



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.PlaceCompletion
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.NormalCharts
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Reg.NormalCharts
theorem _root_.solution {K F T Fr : Type} [Field K] [CharZero K] [Field F] [CommRing T]
    [IsDomain T] [IsDiscreteValuationRing T] [Field Fr] [Algebra T Fr] [IsFractionRing T Fr]
    (io₀ : K →+* F) (io : K →+* Fr) (htriv : ∀ a : K, a ≠ 0 → vV T (io a) = 0) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V)
      (i : Fr →+* FractionRing V) (χ : F →+* V), (∀ x, vV V (i x) = ((1 : ℕ) : ℤ) * vV T x) ∧
      ∀ k, i (io k) = algebraMap V (FractionRing V) (χ (io₀ k)) := by
  obtain ⟨κ, hκ⟩ := exists_corestrict (V := T) io fun a => (mem_range_iff_vV_nonneg _).2 (by
    by_cases ha : a = 0
    · simp [ha, vV]
    · exact (htriv a ha).ge)
  obtain ⟨V, _, _, _, i, χ, hinj, hirr, hloc, hiχ⟩ :=
    @GlobalTheory.DVRBaseChange.exists_unramified_extension K F T _ _ _ io₀.toAlgebra _ _ _ κ.toAlgebra
  replace hiχ : ∀ a, i (κ a) = χ (io₀ a) := hiχ
  obtain ⟨i', r, hr, hi', hv⟩ := exists_ramification (K' := FractionRing V) (F := Fr) i hinj hloc
  have hr1 : r = 1 := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible T
    have := hv (algebraMap T Fr π)
    rw [hi', vV_of_irreducible hπ, vV_of_irreducible (hirr π hπ), mul_one] at this
    exact_mod_cast this.symm
  subst hr1
  exact ⟨V, inferInstance, inferInstance, inferInstance, i', χ, hv,
    fun k => by rw [← hκ, hi', hiχ]⟩
end GlobalTheory.Reg.NormalCharts
