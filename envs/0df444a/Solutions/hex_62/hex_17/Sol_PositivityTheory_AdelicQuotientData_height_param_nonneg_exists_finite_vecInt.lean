-- Prove2me | solution 1 for PositivityTheory.AdelicQuotientData.height_param_nonneg.exists_finite_vecInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:31:15.321024+00:00
-- url     : https://prove2.me/submissions/a5976b89-3ba5-48dd-8762-334b452f5451

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_70.hex_a1.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_HeightParamNonneg
import Theorems.hex_47.hex_cc.Thm_PositivityTheory_AdelicQuotientData_height_param_nonneg_isOpen_vecInt
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.height_param_nonneg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
omit [IsTotallyComplex E]
namespace PositivityTheory.AdelicQuotientData.height_param_nonneg
theorem _root_.solution {C : Set (Fin k → Ad E)} (hC : IsCompact C) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 E)), ∀ y ∈ C, ∀ v, v ∉ S → ∀ i, (y i).2 v ∈ v.adicCompletionIntegers E := by
  classical
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover
    (fun S : Finset (HeightOneSpectrum (𝓞 E)) =>
      {y : Fin k → Ad E | ∀ v, v ∉ S → ∀ i, (y i).2 v ∈ v.adicCompletionIntegers E})
    (fun S => isOpen_vecInt S) (fun y _ => by
      have hfin : (⋃ i, {v : HeightOneSpectrum (𝓞 E) | (y i).2 v ∉ v.adicCompletionIntegers E}).Finite :=
        Set.finite_iUnion fun i => Filter.eventually_cofinite.1 (y i).2.2
      refine Set.mem_iUnion.2 ⟨hfin.toFinset, fun v hv i => ?_⟩
      by_contra h
      exact hv (hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨i, h⟩)))
  refine ⟨T.sup id, fun y hy v hv => ?_⟩
  obtain ⟨S, hS, hyS⟩ := Set.mem_iUnion₂.1 (hT hy)
  exact hyS v fun h => hv (Finset.mem_sup.2 ⟨S, hS, h⟩)
end PositivityTheory.AdelicQuotientData.height_param_nonneg
