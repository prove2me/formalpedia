-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.sigLam_isURepOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:17:25.740284+00:00
-- url     : https://prove2.me/submissions/8ab85791-d7a5-4b01-b2be-d40c32accdfd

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
import Theorems.hex_a0.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_mem_Hlam
import Theorems.hex_e0.hex_24.Thm_ReciprocityTheory_ChartRestriction_DS_sigLam_coe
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
theorem _root_.solution (hgap : StdGap ε lam) (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) : IsURepOn (UJset ε) (sigLam ε Ψ v₀) := by
  have hR := rreg_isURepOn ε
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext x : 1
    show (Hlam ε Ψ v₀).orthogonalProjectionOnto (rreg ε 1 (x : L2 ε)) = x
    rw [hR.1.1]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x
  · intro a ha b hb
    ext x : 1
    apply Subtype.ext
    have hy : rreg ε a (rreg ε b (x : L2 ε)) ∈ Hlam ε Ψ v₀ :=
      rreg_mem_Hlam hgap hP hv₀ a ha _ (rreg_mem_Hlam hgap hP hv₀ b hb _ x.2)
    have e1 : sigLam ε Ψ v₀ (a * b) x = ⟨_, hy⟩ := by
      show (Hlam ε Ψ v₀).orthogonalProjectionOnto (rreg ε (a * b) (x : L2 ε)) = _
      rw [hR.1.2 a ha b hb]
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hy⟩
    rw [e1, ContinuousLinearMap.comp_apply, sigLam_coe hgap hP hv₀ ha, sigLam_coe hgap hP hv₀ hb]
  · intro g hg v
    show ‖((sigLam ε Ψ v₀ g v : Hlam ε Ψ v₀) : L2 ε)‖ = ‖(v : L2 ε)‖
    rw [sigLam_coe hgap hP hv₀ hg v, hR.2.1 g hg]
  · intro v
    exact (Hlam ε Ψ v₀).orthogonalProjectionOnto.continuous.comp_continuousOn (hR.2.2 (v : L2 ε))
end ReciprocityTheory.ChartRestriction.DS
