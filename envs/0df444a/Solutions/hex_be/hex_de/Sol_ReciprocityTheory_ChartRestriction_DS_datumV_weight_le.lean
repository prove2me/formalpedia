-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.datumV_weight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:54:47.065146+00:00
-- url     : https://prove2.me/submissions/cc172b26-5939-45b2-8b86-642f38014c33

import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_65.hex_6a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Exists
import Definitions.hex_c6.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_SingleMulJmComm
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_5b.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumA
import Definitions.hex_3f.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_EqZeroOfDatumEmbeddingEqZero
import Theorems.hex_9d.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_rightDerivative_datum_embedding
import Theorems.hex_a9.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_mem_datumV_iff
import Theorems.hex_de.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_eq_zero_of_datumEmbedding_eq_zero
import Theorems.hex_8b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_weight_le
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
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
variable {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) {v₀ : T.V} (hv₀ : v₀ ≠ 0) {μ : Fin n → ℝ}
    {x : smD ε (rreg ε)} (hx : x ∈ datumV ε Ψ v₀) (hx0 : x ≠ 0)
    (hμ : ∀ a, smE ε (rreg ε) a a x = ((μ a : ℝ) : ℂ) • x) :
    Formalism.MainNotions.S.CDom ε μ (lowK ε lam) := by
  obtain ⟨v, hv⟩ := (mem_datumV_iff hP v₀ x).1 hx
  have hxe : x = ⟨uniformisationL2 ε Ψ v₀ v, datumEmbedding_mem_smooth hP v₀ v⟩ := Subtype.ext hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    apply hx0
    apply Subtype.ext
    rw [hv]
    exact (datumEmbeddingToL2 hP v₀).map_zero
  have hμ' : ∀ a, T.dτ (Matrix.single a a 1) v = ((μ a : ℝ) : ℂ) • v := by
    intro a
    have e1 := rightDerivative_datum_embedding hP v₀ v (a := a) (b := a) rfl
    have e2 := congrArg Subtype.val (hμ a)
    rw [hxe] at e2
    rw [e1, Submodule.coe_smul] at e2
    have e3 : datumEmbeddingToL2 hP v₀ (T.dτ (Matrix.single a a 1) v - ((μ a : ℝ) : ℂ) • v) = 0 := by
      rw [map_sub, map_smul]
      exact sub_eq_zero.2 e2
    exact sub_eq_zero.1 (eq_zero_of_datumEmbedding_eq_zero hP hv₀ e3)
  obtain ⟨c, hc1, hc2⟩ := HW.KType.weight_le T hv0 hμ'
  exact ⟨c, hc1, hc2⟩
end ReciprocityTheory.ChartRestriction.DS
