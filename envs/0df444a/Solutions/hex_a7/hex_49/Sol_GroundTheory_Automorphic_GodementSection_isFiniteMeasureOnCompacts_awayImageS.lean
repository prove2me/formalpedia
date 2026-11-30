-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.isFiniteMeasureOnCompacts_awayImageS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:39:26.212633+00:00
-- url     : https://prove2.me/submissions/9219f012-8476-4a06-9318-815ce2199fc1

import Mathlib
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_ff.hex_c1.Def_GroundTheory_LocalFields_LocalFourierMult
import Definitions.hex_17.hex_b1.Def_GroundTheory_LocalFields_LocalFourierHaar
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Theorems.hex_b6.hex_ed.Thm_GroundTheory_Automorphic_GodementSection_isOpen_intUnitsAtS
import Theorems.hex_4f.hex_78.Thm_GroundTheory_Automorphic_GodementSection_isMulLeftInvariant_awayImageS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology GroundTheory.Global GroundTheory.LocalField
open scoped NumberField.AdeleRing ENNReal NNReal Pointwise
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
variable (S : Finset (HeightOneSpectrum (𝓞 K)))
variable {S}
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {g : (FiniteAdeleRing (𝓞 K) K)ˣ → ℝ≥0∞}
    (hinv : ∀ a b, g (finUnitsSingle S a * b) = g b) (hc : awayImageS S g (intUnitsAtS S) ≠ ∞) :
    IsFiniteMeasureOnCompacts (awayImageS S g) := by
  have := isMulLeftInvariant_awayImageS hinv
  refine ⟨fun C hC ↦ ?_⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun a : C ↦ (a : (v : S) → (v.1.adicCompletion K)ˣ) • intUnitsAtS S)
    (fun a ↦ (isOpen_intUnitsAtS S).smul _)
    (fun c hc ↦ Set.mem_iUnion.2 ⟨⟨c, hc⟩, Set.mem_smul_set.2
      ⟨1, fun v _ ↦ one_mem (intUnitsAt v.1), mul_one c⟩⟩)
  calc awayImageS S g C
      ≤ awayImageS S g (⋃ i ∈ t, (i : (v : S) → (v.1.adicCompletion K)ˣ) • intUnitsAtS S) :=
        measure_mono ht
    _ ≤ ∑ i ∈ t, awayImageS S g ((i : (v : S) → (v.1.adicCompletion K)ˣ) • intUnitsAtS S) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _i ∈ t, awayImageS S g (intUnitsAtS S) :=
        Finset.sum_congr rfl fun i _ ↦ measure_smul _ _ _
    _ < ∞ := ENNReal.sum_lt_top.2 fun _ _ ↦ hc.lt_top
end GroundTheory.Automorphic.GodementSection
