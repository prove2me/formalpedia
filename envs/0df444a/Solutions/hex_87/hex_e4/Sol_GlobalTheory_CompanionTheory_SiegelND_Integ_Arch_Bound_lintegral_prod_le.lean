-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound.lintegral_prod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:31.010166+00:00
-- url     : https://prove2.me/submissions/59d94865-c11a-478a-a450-b183f14342e0

import Mathlib
import Definitions.hex_70.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableHermC
import Definitions.hex_23.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TupCoordApply
import Definitions.hex_7c.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSeminormDiffSLe
import Definitions.hex_e1.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetConjUnitary
import Definitions.hex_4a.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PiDens
import Definitions.hex_e2.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanOrbitalIntegralHuaBound
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a2.hex_82.Thm_PI_AprimeInfG_lintegral_fintype_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Integ.Arch
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Integ GlobalTheory.CompanionTheory.SiegelND.Integ.Arch GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
namespace GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
theorem _root_.solution : ∀ (W : Type) [Fintype W] (n M : ℕ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ h : W × Fin M → EuclideanSpace ℂ (Fin n) → ENNReal, (∀ k, Measurable (h k)) →
    ∫⁻ y : TupV W n M, ∏ k, h k (y k) ≤ ENNReal.ofReal C * ∏ k, ∫⁻ z, h k z := by
  intro W _ n M
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : W × Fin M => EuclideanSpace ℂ (Fin n))
  have hν : (Measure.map L (volume : Measure (TupV W n M))).IsAddHaarMeasure :=
    L.isAddHaarMeasure_map _
  have hπ : (Measure.pi fun _ : W × Fin M => (volume : Measure (EuclideanSpace ℂ (Fin n)))).IsAddHaarMeasure := by
    haveI : ∀ _ : W × Fin M, (volume : Measure (EuclideanSpace ℂ (Fin n))).IsAddHaarMeasure :=
      fun _ => inferInstance
    haveI : MeasurableAdd (EuclideanSpace ℂ (Fin n)) := inferInstance
    first
      | exact Measure.pi.isAddHaarMeasure _
      | exact Measure.pi.isAddHaarMeasure
      | exact @Measure.pi.isAddHaarMeasure (W × Fin M) _ (fun _ => EuclideanSpace ℂ (Fin n)) _
          (fun _ => volume) _ _ _ _ _
  have hνπ := Measure.isAddLeftInvariant_eq_smul (Measure.map L (volume : Measure (TupV W n M)))
    (Measure.pi fun _ : W × Fin M => (volume : Measure (EuclideanSpace ℂ (Fin n))))
  refine ⟨(Measure.addHaarScalarFactor (Measure.map L (volume : Measure (TupV W n M)))
    (Measure.pi fun _ : W × Fin M => (volume : Measure (EuclideanSpace ℂ (Fin n)))) : ℝ),
    NNReal.coe_nonneg _, fun h hh => le_of_eq ?_⟩
  have hm : Measurable fun Y : W × Fin M → EuclideanSpace ℂ (Fin n) => ∏ k, h k (Y k) :=
    Finset.measurable_prod _ fun k _ => (hh k).comp (measurable_pi_apply k)
  have hmap := lintegral_map hm L.continuous.measurable (μ := (volume : Measure (TupV W n M)))
  rw [hνπ] at hmap
  rw [lintegral_smul_measure, PI.AprimeInfG.lintegral_fintype_prod h hh] at hmap
  rw [ENNReal.ofReal_coe_nnreal]
  exact hmap.symm.trans (by rw [ENNReal.smul_def, smul_eq_mul])
end GlobalTheory.CompanionTheory.SiegelND.Integ.Arch.Bound
