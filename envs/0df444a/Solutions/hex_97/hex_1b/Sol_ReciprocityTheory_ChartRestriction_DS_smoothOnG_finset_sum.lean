-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.smoothOnG_finset_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:09:02.273426+00:00
-- url     : https://prove2.me/submissions/5ec45849-5933-44e8-92dd-10c93f053c5e

import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_c4.hex_bd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ContinuousUnitaryMatrix
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono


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
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin n) (Fin n) ℂ → ℂ)
    (h : ∀ i ∈ s, Formalism.REAL.SmoothOnG ε (F i)) : Formalism.REAL.SmoothOnG ε (fun x => ∑ i ∈ s, F i x) := by
  unfold Formalism.REAL.SmoothOnG at h ⊢
  intro g₀ hg₀
  choose! U F hU hgU hF hFU using fun i (hi : i ∈ s) => h i hi g₀ hg₀
  refine ⟨⋂ i ∈ s, U i, fun x => ∑ i ∈ s, F i x, isOpen_biInter_finset fun i hi => hU i hi,
    Set.mem_iInter₂.2 fun i hi => hgU i hi,
    ContDiffOn.sum fun i hi => (hF i hi).mono (Set.biInter_subset_of_mem hi), fun g hg hgJ => ?_⟩
  exact Finset.sum_congr rfl fun i hi => hFU i hi g (Set.mem_iInter₂.1 hg i hi) hgJ
end ReciprocityTheory.ChartRestriction.DS
