-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism.kSpan_resE_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:34:09.583526+00:00
-- url     : https://prove2.me/submissions/ff3cbe8c-7939-42fe-ade9-000cd1bf0eae

import Definitions.hex_5f.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_BridgeExpK
import Definitions.hex_60.hex_55.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_UniqueA
import Definitions.hex_95.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Taylor
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Theorems.hex_95.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_KTypeIsomorphism_coe_resE
import Theorems.hex_54.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kSpan_stable
import Theorems.hex_f0.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_mem_kSpan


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
theorem _root_.solution (hirr : ∀ S' : Submodule ℂ M, S' ≤ V → IsKStableSub ε E S' → S' = ⊥ ∨ S' = V)
    {w : V} (hw0 : w ≠ 0) : kSpan ε (resE E V hst) w = ⊤ := by
  set K := kSpan ε (resE E V hst) w
  have hKs : IsKStableSub ε E (K.map V.subtype) := by
    rintro a b hab _ ⟨y, hy, rfl⟩
    exact ⟨resE E V hst a b y, HW.uq_kSpan_stable ε _ w a b hab y hy, coe_resE hab y⟩
  have hKV : K.map V.subtype ≤ V := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  rcases hirr _ hKV hKs with h | h
  · exfalso
    apply hw0
    have : (w : M) ∈ K.map V.subtype := ⟨w, HW.uq_mem_kSpan ε _ w, rfl⟩
    rw [h, Submodule.mem_bot] at this
    exact Subtype.ext this
  · apply Submodule.map_injective_of_injective V.injective_subtype
    rw [h, Submodule.map_subtype_top]
end ReciprocityTheory.ChartRestriction.DS.KTypeIsomorphism
