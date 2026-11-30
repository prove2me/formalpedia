-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.iSup_comap_eq_predictable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T21:09:54.624658+00:00
-- url     : https://prove2.me/submissions/9419a13c-a249-4a78-a217-1f6eda8136a3

import Definitions.hex_0c.hex_c7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F004
import Theorems.hex_6d.hex_60.Thm_ProbabilityTheory_ElementaryPredictableSet_coe_indicator
import Theorems.hex_14.hex_c5.Thm_ProbabilityTheory_ElementaryPredictableSet_generateFrom_eq_predictable
import Theorems.hex_d3.hex_f5.Thm_ProbabilityTheory_SimpleProcess_isStronglyPredictable
open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology
open ProbabilityTheory
variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}
attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod
namespace ElementaryPredictableSet
end ElementaryPredictableSet
namespace SimpleProcess
section Module
end Module
section ToFun
end ToFun
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
section Assoc
section Bilin
variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]
end Bilin
section Comp
variable [SecondCountableTopology (F →L[ℝ] G)]
variable [SecondCountableTopology (E →L[ℝ] F)]
variable [SecondCountableTopology (E →L[ℝ] G)]
omit mE [SecondCountableTopology E]
end Comp
section SMul
end SMul
end Assoc
end SimpleProcess
section Indicator
namespace ElementaryPredictableSet
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
open scoped SimpleProcess
end ElementaryPredictableSet
end Indicator
namespace ElementaryPredictableSet
end ElementaryPredictableSet
open ProbabilityTheory.SimpleProcess
variable (E 𝓕) in
theorem solution [(Filter.atTop : Filter ι).IsCountablyGenerated]
    [MeasurableSingletonClass E] [Nontrivial E] :
    (⨆ V : SimpleProcess E 𝓕, mE.comap (Function.uncurry ⇑V)) = 𝓕.predictable := by
  apply le_antisymm
  · rw [iSup_le_iff]
    intro V
    simp [(isStronglyPredictable V).measurable.comap_le]
  · rw [← ElementaryPredictableSet.generateFrom_eq_predictable]
    apply MeasurableSpace.generateFrom_le
    rintro _ ⟨S, rfl⟩
    simp_rw [MeasurableSpace.measurableSet_iSup, MeasurableSpace.measurableSet_comap]
    apply MeasurableSpace.GenerateMeasurable.basic
    let ⟨(e : E), f_ne⟩ := exists_ne 0
    use S.indicator e, {e}, measurableSet_singleton e
    simp only [ElementaryPredictableSet.coe_indicator, ElementaryPredictableSet.toSet,
      Function.uncurry_curry]
    classical
    erw [Set.indicator_const_preimage_eq_union]
    simp [f_ne.symm]
