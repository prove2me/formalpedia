-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.isFiniteMeasureOnCompacts_addAwayImageS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:29:30.035244+00:00
-- url     : https://prove2.me/submissions/82ee9c1a-b3fd-402e-97f6-3c5eeedaf417

import Mathlib
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_1c.hex_02.Def_GroundTheory_AutomorphicForms_GL2_FiniteAdeleDecomp
import Theorems.hex_d7.hex_f3.Thm_GroundTheory_Automorphic_GodementSection_isOpen_intS
import Theorems.hex_77.hex_00.Thm_GroundTheory_Automorphic_GodementSection_isAddLeftInvariant_addAwayImageS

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
theorem _root_.solution {g : FiniteAdeleRing (𝓞 K) K → ℝ≥0∞}
    (hinv : ∀ a x, g (adeleSingleS S a + x) = g x) (hc : addAwayImageS S g (intS S) ≠ ∞) :
    IsFiniteMeasureOnCompacts (addAwayImageS S g) := by
  have := isAddLeftInvariant_addAwayImageS hinv
  refine ⟨fun C hC ↦ ?_⟩
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover
    (fun a : C ↦ (a : (v : S) → v.1.adicCompletion K) +ᵥ intS S)
    (fun a ↦ (isOpen_intS S).vadd _)
    (fun c hc ↦ Set.mem_iUnion.2 ⟨⟨c, hc⟩, Set.mem_vadd_set.2
      ⟨0, fun v _ ↦ zero_mem (v.1.adicCompletionIntegers K), add_zero c⟩⟩)
  calc addAwayImageS S g C
      ≤ addAwayImageS S g (⋃ i ∈ t, (i : (v : S) → v.1.adicCompletion K) +ᵥ intS S) :=
        measure_mono ht
    _ ≤ ∑ i ∈ t, addAwayImageS S g ((i : (v : S) → v.1.adicCompletion K) +ᵥ intS S) :=
        measure_biUnion_finset_le _ _
    _ = ∑ _i ∈ t, addAwayImageS S g (intS S) :=
        Finset.sum_congr rfl fun i _ ↦ measure_vadd _ _ _
    _ < ∞ := ENNReal.sum_lt_top.2 fun _ _ ↦ hc.lt_top
end GroundTheory.Automorphic.GodementSection
