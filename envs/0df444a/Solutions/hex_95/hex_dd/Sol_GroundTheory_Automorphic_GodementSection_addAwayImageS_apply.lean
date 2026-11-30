-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.addAwayImageS_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:57.015135+00:00
-- url     : https://prove2.me/submissions/49b72b73-4493-4e63-8318-10a3828a0521

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Theorems.hex_fb.hex_68.Thm_GroundTheory_Automorphic_GodementSection_measurable_adeleAtS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise ValuativeRel
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
variable {S}
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution (g : FiniteAdeleRing (𝓞 K) K → ℝ≥0∞)
    {A : Set ((v : S) → v.1.adicCompletion K)} (hA : MeasurableSet A) :
    addAwayImageS S g A = ∫⁻ x, (adeleAtS S ⁻¹' A).indicator g x ∂finiteAdeleMeasure K := by
  rw [addAwayImageS, Measure.map_apply (measurable_adeleAtS S) hA,
    withDensity_apply _ (measurable_adeleAtS S hA), lintegral_indicator (measurable_adeleAtS S hA)]
end GroundTheory.Automorphic.GodementSection
