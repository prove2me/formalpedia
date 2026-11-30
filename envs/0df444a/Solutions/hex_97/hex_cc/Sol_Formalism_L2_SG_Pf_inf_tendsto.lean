-- Prove2me | solution 1 for Formalism.L2.SG.Pf.inf_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:09.578488+00:00
-- url     : https://prove2.me/submissions/1967ff5d-272c-4a2e-988c-9b833912abc4

import Mathlib
import Definitions.hex_2b.hex_f7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ProjRows
import Definitions.hex_17.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_RightRegularIsometricMultiplicative
import Definitions.hex_c5.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_RegUnitary
import Theorems.hex_d3.hex_fb.Thm_Formalism_L2_SG_Pf_muInf_right
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open MeasureTheory Set Filter Topology NumberField
open scoped ENNReal InnerProductSpace symmDiff
open Formalism.MainNotions.S Formalism.MainNotions.LeviCoordinates
variable (I : AutInst)
namespace Formalism.L2.SG.Pf
theorem _root_.solution {C : Set I.Ginf} (hC : MeasurableSet C) (hfin : ProjRows.muInf I C ≠ ∞) :
    Tendsto (fun g : I.Ginf => ProjRows.muInf I (C \ (fun x => x * g) ⁻¹' C)) (𝓝 1) (𝓝 0) := by
  haveI := muInf_right I
  let F : C(I.Ginf, C(I.Ginf, I.Ginf)) :=
    ContinuousMap.curry ⟨fun p : I.Ginf × I.Ginf => p.2 * p.1, continuous_snd.mul continuous_fst⟩
  have hF : ∀ a x : I.Ginf, F a x = x * a := fun a x => rfl
  have hmp : ∀ a : I.Ginf, MeasurePreserving (F a) (ProjRows.muInf I) (ProjRows.muInf I) := fun a =>
    measurePreserving_mul_right (ProjRows.muInf I) a
  have key := tendsto_measure_symmDiff_preimage_nhds_zero (F.continuous.tendsto 1)
    (by filter_upwards with a; exact hmp a) (hmp 1) hC.nullMeasurableSet hfin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds key (fun _ => zero_le)
    (fun g => measure_mono ?_)
  intro x hx
  rw [Set.mem_symmDiff]
  refine Or.inr ⟨?_, ?_⟩
  · show F 1 x ∈ C
    rw [hF, mul_one]
    exact hx.1
  · show ¬ F g x ∈ C
    rw [hF]
    exact hx.2
end Formalism.L2.SG.Pf
