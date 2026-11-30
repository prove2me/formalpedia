-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.kfin_wts_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:26:25.351523+00:00
-- url     : https://prove2.me/submissions/82b958be-1b45-424d-8d2c-4bc13caa8a19

import Definitions.hex_4a.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_ExistsKhwGenSubOfKType
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_76.hex_c1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasimirGapAtNoncompactWeight
import Definitions.hex_c4.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsKfin
import Theorems.hex_84.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_kfin_wt_orth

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
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (S : Submodule ℂ H) [FiniteDimensional ℂ S] :
    {μ : Fin n → ℝ | ∃ s ∈ S, s ≠ 0 ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ s}.Finite := by
  classical
  have hc : ∀ μ : {μ : Fin n → ℝ | ∃ s ∈ S, s ≠ 0 ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ s},
      ∃ s ∈ S, s ≠ 0 ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ (μ : Fin n → ℝ) s := fun μ => μ.2
  choose f hfS hf0 hfw using hc
  let g : {μ : Fin n → ℝ | ∃ s ∈ S, s ≠ 0 ∧ Formalism.MainNotions.S.IsWtOn (Formalism.REAL.Kset ε) σ μ s} → S :=
    fun μ => ⟨f μ, hfS μ⟩
  have hli : LinearIndependent ℂ (S.subtype ∘ g) := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      exact hf0 i
    · intro i j hij
      exact kfin_wt_orth hσ (hfw i) (hfw j) (fun h => hij (Subtype.ext h))
  have hfin := (LinearIndependent.of_comp S.subtype hli).finite
  exact Set.finite_coe_iff.mp hfin
end ReciprocityTheory.ChartRestriction.DS
