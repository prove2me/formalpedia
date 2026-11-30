-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.sigLam_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:19:22.681249+00:00
-- url     : https://prove2.me/submissions/ad99eb0e-0c86-4eed-83fc-0b4b3577eb59

import Definitions.hex_22.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEab
import Definitions.hex_1a.hex_93.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumInj
import Definitions.hex_29.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumIrr
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Definitions.hex_f0.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsLowK
import Definitions.hex_24.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsAdm
import Definitions.hex_0e.hex_3f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsSchur
import Definitions.hex_ec.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquiv
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_12.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IrredA
import Definitions.hex_f0.hex_e6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_MultOneA
import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Theorems.hex_8b.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_isKTypeOf_map_iff
import Theorems.hex_b1.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_subtype_sigLam
import Theorems.hex_94.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_map_subtype_le_closGen
import Theorems.hex_86.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_data_admissible
import Theorems.hex_4e.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_casimir
import Theorems.hex_9a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_isKIrrHW
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_kStable
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn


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
variable {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
variable {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) (μ : Fin n → ℝ) :
    FiniteDimensional ℂ
      (sSup {S : Submodule ℂ (Hlam ε Ψ v₀) | Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ v₀) μ S} :
        Submodule ℂ (Hlam ε Ψ v₀)) := by
  have hinj : Function.Injective (Hlam ε Ψ v₀).subtype := Subtype.val_injective
  have hint := subtype_sigLam hgap hP hv₀
  have hfin := data_admissible hgap (rreg_isURepOn ε) (isDerivedOn_smE (rreg_isURepOn ε))
    (datumV_isKIrrHW hP hv₀) (datumV_casimir hP v₀) (datumV_kStable hP v₀) μ
  have hle : (sSup {S : Submodule ℂ (Hlam ε Ψ v₀) | Formalism.MainNotions.S.IsKTypeOf ε (sigLam ε Ψ v₀) μ S}).map
      (Hlam ε Ψ v₀).subtype ≤ sSup {S : Submodule ℂ (L2 ε) |
        S ≤ closGen (smE ε (rreg ε)) (datumV ε Ψ v₀) ∧ Formalism.MainNotions.S.IsKTypeOf ε (rreg ε) μ S} := by
    rw [Submodule.map_le_iff_le_comap]
    refine sSup_le fun S hS => ?_
    rw [← Submodule.map_le_iff_le_comap]
    exact le_sSup ⟨map_subtype_le_closGen S, (isKTypeOf_map_iff _ hinj hint μ S).1 hS⟩
  have := Submodule.finiteDimensional_of_le hle
  exact (Submodule.equivMapOfInjective _ hinj _).symm.finiteDimensional
end ReciprocityTheory.ChartRestriction.DS
