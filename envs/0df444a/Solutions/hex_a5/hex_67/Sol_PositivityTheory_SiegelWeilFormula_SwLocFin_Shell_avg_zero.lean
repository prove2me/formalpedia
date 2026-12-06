-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.avg_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:57:31.086196+00:00
-- url     : https://prove2.me/submissions/007e4634-9f02-482e-9b0e-9265e212d02e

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
theorem solution {H V : Type*} [TopologicalSpace H] [MeasurableSpace H] [OpensMeasurableSpace H]
    [TopologicalSpace V] [MeasurableSpace V] [OpensMeasurableSpace V] [SecondCountableTopology H]
    [SecondCountableTopology V]
    (ν : Measure H) (m : Measure V) [SFinite ν] [SFinite m] (U : Set V) (S : Set H) (f : H → ℂ) (χ : H → V → ℂ)
    (φ : V → H → H) (hU0 : m U ≠ 0) (hUf : m U ≠ ⊤)
    (hφ : ∀ x ∈ U, ∫ b in S, f (φ x b) ∂ν = ∫ b in S, f b ∂ν)
    (hfφ : ∀ x ∈ U, ∀ b ∈ S, f (φ x b) = f b * χ b x)
    (hχ0 : ∀ b ∈ S, ∫ x in U, χ b x ∂m = 0) (hχ1 : ∀ b x, ‖χ b x‖ ≤ 1)
    (hχc : Continuous fun p : V × H => χ p.2 p.1) (hSm : MeasurableSet S) (hUm : MeasurableSet U) :
    ∫ b in S, f b ∂ν = 0 := by
  by_cases hf : IntegrableOn f S ν
  swap
  · exact integral_undef hf
  have hfin : IsFiniteMeasure (m.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hUf⟩

  have step1 : ∀ x ∈ U, ∫ b in S, f b ∂ν = ∫ b in S, f b * χ b x ∂ν := by
    intro x hx
    rw [← hφ x hx]
    exact setIntegral_congr_fun hSm fun b hb => hfφ x hx b hb

  have hint : Integrable (Function.uncurry fun (x : V) (b : H) => f b * χ b x) ((m.restrict U).prod (ν.restrict S)) := by
    have h1 : Integrable (fun p : V × H => (1 : ℂ) * f p.2) ((m.restrict U).prod (ν.restrict S)) :=
      (integrable_const (1 : ℂ)).mul_prod hf
    refine h1.mono ?_ ?_
    · refine (hf.aestronglyMeasurable.comp_snd).mul ?_
      exact hχc.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun p => ?_
      show ‖f p.2 * χ p.2 p.1‖ ≤ ‖(1 : ℂ) * f p.2‖
      rw [one_mul, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hχ1 _ _)
  have step2 : ∫ x in U, (∫ b in S, f b ∂ν) ∂m = ∫ x in U, (∫ b in S, f b * χ b x ∂ν) ∂m :=
    setIntegral_congr_fun hUm fun x hx => step1 x hx
  rw [integral_integral_swap hint] at step2
  have step3 : ∫ b in S, (∫ x in U, f b * χ b x ∂m) ∂ν = 0 := by
    have : ∀ b ∈ S, ∫ x in U, f b * χ b x ∂m = 0 := fun b hb => by rw [integral_const_mul, hχ0 b hb, mul_zero]
    rw [setIntegral_congr_fun hSm this, integral_zero]
  rw [step3, setIntegral_const, smul_eq_zero] at step2
  rcases step2 with h | h
  · exfalso; simp [Measure.real, ENNReal.toReal_eq_zero_iff, hU0, hUf] at h
  · exact h
