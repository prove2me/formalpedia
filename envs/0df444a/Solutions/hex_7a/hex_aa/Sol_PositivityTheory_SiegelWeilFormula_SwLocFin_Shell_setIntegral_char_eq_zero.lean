-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.setIntegral_char_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:45:30.26889+00:00
-- url     : https://prove2.me/submissions/9059b646-9dde-40a9-afe5-9bd3fedad7be

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
theorem solution {V : Type*} [AddCommGroup V] [MeasurableSpace V] [MeasurableAdd V]
    (m : Measure V) [m.IsAddLeftInvariant] (U : AddSubgroup V) (hU : MeasurableSet (U : Set V))
    (χ : V → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) {x₀ : V} (hx₀ : x₀ ∈ U) (hne : χ x₀ ≠ 1) :
    ∫ x in (U : Set V), χ x ∂m = 0 := by
  have key : ∫ x in (U : Set V), χ x ∂m = χ x₀ * ∫ x in (U : Set V), χ x ∂m := by
    rw [← integral_indicator hU]
    conv_lhs => rw [← integral_add_left_eq_self _ x₀]
    rw [← integral_const_mul]
    congr 1; ext x
    by_cases hx : x ∈ U
    · have : x₀ + x ∈ U := U.add_mem hx₀ hx
      rw [Set.indicator_of_mem (show x₀ + x ∈ (U : Set V) from this), Set.indicator_of_mem (show x ∈ (U : Set V) from hx), hχ]
    · have : x₀ + x ∉ U := fun h => hx (by simpa using U.sub_mem h hx₀)
      rw [Set.indicator_of_notMem (show x₀ + x ∉ (U : Set V) from this), Set.indicator_of_notMem (show x ∉ (U : Set V) from hx), mul_zero]
  have h1 : (1 - χ x₀) * ∫ x in (U : Set V), χ x ∂m = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h
