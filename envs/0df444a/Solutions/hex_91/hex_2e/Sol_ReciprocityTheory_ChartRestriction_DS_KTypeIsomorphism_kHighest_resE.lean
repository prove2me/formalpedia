-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.kHighest_resE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:05.729217+00:00
-- url     : https://prove2.me/submissions/14528b4e-bb19-4b47-b86a-d9f76cdbf68f

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Theorems.hex_95.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_coe_resE
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
open Formalism.REAL
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
variable {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {hst : IsKStableSub ε E V}
namespace ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
theorem _root_.solution {Λ : Fin n → ℝ} {w : M} (hwV : w ∈ V) (hw : IsKHWVec ε E Λ w) :
    KHighest ε (resE E V hst) Λ (⟨w, hwV⟩ : V) := by
  refine ⟨fun a => ?_, fun a b hab he => ?_⟩
  · apply Subtype.ext
    rw [coe_resE rfl, Submodule.coe_smul]
    exact hw.1 a
  · apply Subtype.ext
    rw [coe_resE he]
    exact hw.2 a b hab he
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
