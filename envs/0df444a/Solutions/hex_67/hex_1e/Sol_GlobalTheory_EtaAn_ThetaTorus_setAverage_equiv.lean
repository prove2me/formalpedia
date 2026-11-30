-- Prove2me | solution 1 for GlobalTheory.EtaAn.ThetaTorus.setAverage_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:40:39.930288+00:00
-- url     : https://prove2.me/submissions/ed9b169d-02cf-4ec7-b5d7-487d108379dd

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_f6.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ThetaFunctionTorusL2Norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree GlobalTheory.EtaForm GlobalTheory.EtaAn GlobalTheory.ArcQ
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EtaAn GlobalTheory.EtaAn.ThetaTorus
open MeasureTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open MeasureTheory
namespace GlobalTheory.EtaAn.ThetaTorus
namespace _root_.GlobalTheory.EtaAn.ThetaTorus
theorem _root_.solution {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W]
    (m₁ : Measure V) [m₁.IsAddHaarMeasure] (m₂ : Measure W) [m₂.IsAddHaarMeasure]
    (e : V ≃L[ℝ] W) (s : Set W) (f : W → ℝ) :
    ⨍ w in s, f w ∂m₂ = ⨍ v in e ⁻¹' s, f (e v) ∂m₁ := by
  set ν : Measure W := Measure.map e m₁
  have hc := Measure.isAddLeftInvariant_eq_smul m₂ ν
  set c := m₂.addHaarScalarFactor ν
  have hpos : (0 : ℝ) < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure m₂ ν
  let e' : V ≃ᵐ W := e.toHomeomorph.toMeasurableEquiv
  have hν : ν = Measure.map e' m₁ := rfl
  have hint : ∫ w in s, f w ∂ν = ∫ v in e ⁻¹' s, f (e v) ∂m₁ := by
    rw [hν]; exact setIntegral_map_equiv e' f s
  have hmeas : ν.real s = m₁.real (e ⁻¹' s) := by
    rw [hν, measureReal_def, measureReal_def, e'.map_apply]; rfl
  rw [setAverage_eq, setAverage_eq, hc, Measure.restrict_smul, integral_smul_nnreal_measure, hint,
    measureReal_nnreal_smul_apply, hmeas, NNReal.smul_def, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    mul_inv, _root_.mul_mul_mul_comm, inv_mul_cancel₀ hpos.ne', _root_.one_mul]
end _root_.GlobalTheory.EtaAn.ThetaTorus
end GlobalTheory.EtaAn.ThetaTorus
